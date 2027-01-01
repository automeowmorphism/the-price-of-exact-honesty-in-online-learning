module

public import Honest.Honesty

/-!
# Rules with a reserve expert

The probabilities of all experts but one are given, and the reserve gets the rest.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N T n : ℕ}

/-- Probabilities `u` for the experts other than the reserve `a`, each affine in its own loss
and in that of the reserve, with a negative and a positive slope. -/
structure Partial (N T : ℕ) (a : Fin N) where
  u : (n : ℕ) → Losses N n → Fin N → ℝ
  other : ∃ i, i ≠ a
  measurable : ∀ n ≤ T, ∀ i ≠ a, Measurable fun x ↦ u n x i
  nonneg : ∀ n ≤ T, ∀ x : Losses N n, x.InCube → ∀ i ≠ a, 0 ≤ u n x i
  sum_le : ∀ n ≤ T, ∀ x : Losses N n, x.InCube → ∑ i ∈ Finset.univ.erase a, u n x i ≤ 1
  own : ∀ n ≤ T, ∀ (s : Fin n) (i : Fin N), i ≠ a → ∃ B : Losses N n → ℝ,
    (∀ x, x.InCube → B x < 0) ∧ (∀ x v, B (Function.update x s v) = B x) ∧
    ∀ (x : Losses N n) (y : ℝ), u n (x.set s i y) i = u n x i + B x * (y - x s i)
  res : ∀ n ≤ T, ∀ (s : Fin n) (i : Fin N), i ≠ a → ∃ B : Losses N n → ℝ,
    (∀ x, x.InCube → 0 < B x) ∧ (∀ x v, B (Function.update x s v) = B x) ∧
    ∀ (x : Losses N n) (y : ℝ), u n (x.set s a y) i = u n x i + B x * (y - x s a)

/-- The reserve gets the remaining probability. -/
def Partial.rule {a : Fin N} (U : Partial N T a) : Rule N T where
  p n x i := if i = a then 1 - ∑ j ∈ Finset.univ.erase a, U.u n x j else U.u n x i
  measurable n hn i := by
    by_cases h : i = a
    · simp only [h, ite_true]
      exact measurable_const.sub (Finset.measurable_fun_sum _ fun j hj ↦
        U.measurable n hn j (Finset.ne_of_mem_erase hj))
    · simp only [h, ite_false]; exact U.measurable n hn i h
  nonneg n hn x hx i := by
    by_cases h : i = a
    · simp only [h, ite_true]; linarith [U.sum_le n hn x hx]
    · simp only [h, ite_false]; exact U.nonneg n hn x hx i h
  sum_one n hn x hx := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    simp only [ite_true]
    have h : ∑ j ∈ Finset.univ.erase a,
        (if j = a then 1 - ∑ k ∈ Finset.univ.erase a, U.u n x k else U.u n x j) =
        ∑ j ∈ Finset.univ.erase a, U.u n x j :=
      Finset.sum_congr rfl fun j hj ↦ ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [h]; ring
  slope n hn s i := by
    by_cases h : i = a
    · subst h
      choose! B hB using U.res n hn s
      refine ⟨fun x ↦ -∑ j ∈ Finset.univ.erase i, B j x, fun x hx ↦ ?_, fun x v ↦ ?_,
        fun x _ y _ ↦ ?_⟩
      · obtain ⟨j, hj⟩ := U.other
        have : 0 < ∑ j ∈ Finset.univ.erase i, B j x :=
          Finset.sum_pos (fun j hj ↦ (hB j (Finset.ne_of_mem_erase hj)).1 x hx)
            ⟨j, Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩⟩
        linarith
      · exact congrArg Neg.neg
          (Finset.sum_congr rfl fun j hj ↦ (hB j (Finset.ne_of_mem_erase hj)).2.1 x v)
      · simp only [ite_true]
        rw [Finset.sum_congr rfl fun j hj ↦ (hB j (Finset.ne_of_mem_erase hj)).2.2 x y,
          Finset.sum_add_distrib, ← Finset.sum_mul]
        ring
    · obtain ⟨B, h1, h2, h3⟩ := U.own n hn s i h
      exact ⟨B, h1, h2, fun x _ y _ ↦ by simp only [h, ite_false]; exact h3 x y⟩

end HonestForecasters
