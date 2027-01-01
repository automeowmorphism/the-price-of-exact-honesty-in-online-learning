module

public import Honest.MixedExpansion
public import Honest.Slope

/-!
# Transfers between two experts

The derivative of a product of two weights in the loss of one of the experts, and its controls.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N : ℕ} {η a σ C : ℝ} {T M k : ℕ} {F g : (Fin N → ℝ) → ℝ}

theorem Good.le {d : ℕ} {c c' : ℕ → ℝ} {F' : (Fin N → ℝ) → ℝ} (H : Good d c F g)
    (h : ∀ l z, c l * F z ≤ c' l * F' z) : Good d c' F' g := by
  induction d generalizing c c' g with
  | zero => exact fun z ↦ (H z).trans (h 0 z)
  | succ d ih =>
    exact ⟨fun z ↦ (H.1 z).trans (h 0 z), H.2.1, fun v hv ↦ ih (H.2.2 v hv) fun l ↦ h (l + 1)⟩

/-- Rescaling the function and its majorant. -/
theorem Dom.smul (H : Dom a C F g) (ha : 0 ≤ a) (hC : 0 ≤ C) (hF : ∀ z, 0 ≤ F z) {b b' : ℝ}
    (hb : |b| ≤ b') : Dom a C (fun z ↦ b' * F z) fun z ↦ b * g z := fun d ↦
  ((H d).const_mul b).le fun l z ↦ by
    have := mul_le_mul_of_nonneg_right hb (mul_nonneg (gc_nonneg ha hC l) (hF z))
    linarith

theorem Dom.sum {ι : Type*} (s : Finset ι) (F g : ι → (Fin N → ℝ) → ℝ)
    (H : ∀ i ∈ s, Dom a C (F i) (g i)) :
    Dom a C (fun z ↦ ∑ i ∈ s, F i z) fun z ↦ ∑ i ∈ s, g i z := fun d ↦ by
  simpa using Good.sum (c := gc a C) s (fun _ ↦ 1) F g (by simp) fun i hi ↦ H i hi d

theorem Maj.const_mul (hF : Maj η F) {b : ℝ} (hb : 0 ≤ b) : Maj η fun z ↦ b * F z where
  nonneg z := mul_nonneg hb (hF.nonneg z)
  up z v hv := by
    have := mul_le_mul_of_nonneg_left (hF.up z v hv) hb; linarith
  down z v hv := by
    have := mul_le_mul_of_nonneg_left (hF.down z v hv) hb; linarith
  avg {B x} hB z := by
    rw [act_smul_fun]
    have := mul_le_mul_of_nonneg_left (hF.avg hB z) hb; linarith

theorem Maj.sum {ι : Type*} (s : Finset ι) (F : ι → (Fin N → ℝ) → ℝ)
    (h : ∀ i ∈ s, Maj η (F i)) : Maj η fun z ↦ ∑ i ∈ s, F i z where
  nonneg z := Finset.sum_nonneg fun i hi ↦ (h i hi).nonneg z
  up z v hv := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦ (h i hi).up z v hv
  down z v hv := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦ (h i hi).down z v hv
  avg {B x} hB z := by
    have e : (fun z ↦ ∑ i ∈ s, F i z) = ∑ i ∈ s, F i := by funext z; rw [Finset.sum_apply]
    rw [e, map_sum, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi ↦ (h i hi).avg hB z

section
variable [NeZero N]

/-- The product `q r z i * q r' z j`. -/
abbrev two (r r' : ℝ) (i j : Fin N) : List (ℝ × Fin N) := [(r, i), (r', j)]

/-- The sum of the absolute values of the terms in the derivative of a product of two weights. -/
def dtwo (r r' : ℝ) (i j : Fin N) (z : Fin N → ℝ) : ℝ :=
  ∑ b, (if b = i then r' else r) * mq ((if b = i then r' else r, b) :: two r r' i j) z

theorem D_two {r r' : ℝ} {i j : Fin N} (hij : i ≠ j) :
    D (bv i 1) (mq (two r r' i j)) = fun z ↦ ∑ b, (if b = i then r' else -r) *
      mq ((if b = i then r' else r, b) :: two r r' i j) z := by
  funext z
  have h1 : ∀ r : ℝ, ∑ b, q r z b * (bv i 1 : Fin N → ℝ) b = q r z i := fun r ↦ by
    simp [Pi.single_apply]
  have h2 : (bv i 1 : Fin N → ℝ) i = 1 := Pi.single_eq_same i 1
  have h3 : (bv i 1 : Fin N → ℝ) j = 0 := Pi.single_eq_of_ne hij.symm 1
  rw [D_mq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h4 : ∑ b ∈ Finset.univ.erase i, (if b = i then r' else -r) *
      mq ((if b = i then r' else r, b) :: two r r' i j) z =
      -r * (∑ b ∈ Finset.univ.erase i, q r z b) * mq (two r r' i j) z := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [Finset.ne_of_mem_erase hb, ite_false, mq_cons]; ring
  have h5 := Finset.add_sum_erase Finset.univ (fun m ↦ q r z m) (Finset.mem_univ i)
  rw [sum_q] at h5
  rw [h4, show ∑ m ∈ Finset.univ.erase i, q r z m = 1 - q r z i by linarith]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, h2, h3, ite_true,
    mq_cons (r', i)]
  ring

omit [NeZero N] in
theorem two_mem {r r' : ℝ} (hr : r ∈ Set.Icc 0 η) (hr' : r' ∈ Set.Icc 0 η) (i j : Fin N) :
    ∀ p ∈ two r r' i j, p.1 ∈ Set.Icc 0 η := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> assumption

theorem maj_two {r r' : ℝ} (hη : 0 ≤ η) (hr : r ∈ Set.Icc 0 η) (hr' : r' ∈ Set.Icc 0 η)
    (i j : Fin N) : Maj η (mq (two r r' i j)) :=
  maj_mq hη _ (two_mem hr hr' i j) (by simp)

theorem dom_two {r r' : ℝ} (hη : 0 ≤ η) (hr : r ∈ Set.Icc 0 η) (hr' : r' ∈ Set.Icc 0 η)
    (i j : Fin N) : Dom (2 * η) 1 (mq (two r r' i j)) (mq (two r r' i j)) :=
  dom_mq hη _ (two_mem hr hr' i j) (by simp)

omit [NeZero N] in
theorem three_mem {r r' : ℝ} (hr : r ∈ Set.Icc 0 η) (hr' : r' ∈ Set.Icc 0 η) (i j b : Fin N) :
    ∀ p ∈ (if b = i then r' else r, b) :: two r r' i j, p.1 ∈ Set.Icc 0 η := by
  intro p hp
  rcases List.mem_cons.1 hp with rfl | hp
  · dsimp only; split_ifs <;> assumption
  · exact two_mem hr hr' i j p hp

theorem maj_dtwo {r r' : ℝ} (hη : 0 ≤ η) (hr : r ∈ Set.Icc 0 η) (hr' : r' ∈ Set.Icc 0 η)
    (i j : Fin N) : Maj η (dtwo r r' i j) :=
  Maj.sum _ _ fun b _ ↦ (maj_mq hη _ (three_mem hr hr' i j b) (by simp)).const_mul (by
    split_ifs; exacts [hr'.1, hr.1])

theorem dom_dtwo {r r' : ℝ} (hη : 0 ≤ η) (hr : r ∈ Set.Icc 0 η) (hr' : r' ∈ Set.Icc 0 η)
    {i j : Fin N} (hij : i ≠ j) : Dom (2 * η) 1 (dtwo r r' i j) (D (bv i 1) (mq (two r r' i j))) := by
  rw [D_two hij]
  refine Dom.sum _ _ _ fun b _ ↦ (dom_mq hη _ (three_mem hr hr' i j b) (by simp)).smul
    (by positivity) zero_le_one (fun z ↦ (mq_pos _ z).le) ?_
  split_ifs
  · rw [abs_of_nonneg hr'.1]
  · rw [abs_neg, abs_of_nonneg hr.1]

/-- The derivative of a weight in its own loss, up to the sign. -/
def ownd (r : ℝ) (i : Fin N) (z : Fin N → ℝ) : ℝ := r * (q r z i * (1 - q r z i))

theorem sum_erase_q (r : ℝ) (i : Fin N) (z : Fin N → ℝ) :
    ∑ j ∈ Finset.univ.erase i, q r z j = 1 - q r z i := by
  have h := Finset.add_sum_erase Finset.univ (fun m ↦ q r z m) (Finset.mem_univ i)
  rw [sum_q] at h; linarith

theorem ownd_eq (r : ℝ) (i : Fin N) (z : Fin N → ℝ) :
    ownd r i z = ∑ j ∈ Finset.univ.erase i, r * mq (two r r i j) z := by
  rw [← Finset.mul_sum, ownd, ← sum_erase_q, Finset.mul_sum]
  simp [mq]

theorem maj_ownd {r : ℝ} (hη : 0 ≤ η) (hr : r ∈ Set.Icc 0 η) (i : Fin N) : Maj η (ownd r i) := by
  rw [funext (ownd_eq r i)]
  exact Maj.sum _ _ fun j _ ↦ (maj_two hη hr hr i j).const_mul hr.1

theorem dtwo_eq (r r' : ℝ) (i j : Fin N) (z : Fin N → ℝ) : dtwo r r' i j z =
    (r' * q r' z i + r * (1 - q r z i)) * (q r z i * q r' z j) := by
  rw [dtwo, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← sum_erase_q, Finset.mul_sum, add_mul,
    Finset.sum_mul]
  congr 1
  · simp [mq]; ring
  · refine Finset.sum_congr rfl fun b hb ↦ ?_
    simp [Finset.ne_of_mem_erase hb, mq]; ring

theorem sum_dtwo (r r' : ℝ) (i : Fin N) (z : Fin N → ℝ) :
    ∑ j ∈ Finset.univ.erase i, (dtwo r r' i j z + dtwo r' r i j z) = ownd r i z + ownd r' i z := by
  simp only [dtwo_eq, Finset.sum_add_distrib, ← Finset.mul_sum, sum_erase_q, ownd]
  ring

theorem sum_two (r r' : ℝ) (i : Fin N) (z : Fin N → ℝ) :
    ∑ j ∈ Finset.univ.erase i, mq (two r r' i j) z = q r z i * (1 - q r' z i) := by
  rw [← sum_erase_q, Finset.mul_sum]
  simp [mq]

omit [NeZero N] in
theorem est_comm (i j : Fin N) (x : Fin N → ℝ) : est i j x = est j i x := by
  have h : rest i j x = rest j i x := by
    funext u; simp only [rest]; simp only [or_comm]
  rw [est, est, h]; abel

omit [NeZero N] in
theorem avgOp_comm (k : ℕ) (i j : Fin N) (x : ℕ → Fin N → ℝ) (A : Finset ℕ) :
    avgOp k i j x A = avgOp k j i x A := by
  simp only [avgOp, est_comm i j]

omit [NeZero N] in
theorem act_slopeOp (k : ℕ) (i a j : Fin N) (x : ℕ → Fin N → ℝ) (A : Finset ℕ)
    (g : (Fin N → ℝ) → ℝ) : act (slopeOp k i a j x A) g 0 =
      1 / (1 / N : ℝ) * (act (E (fun s ↦ Lop (1 / N) (x s)) (fun s ↦ est i a (x s)) A k) g
          (0 + (1 / N : ℝ) • bv j 1) -
        act (E (fun s ↦ Lop (1 / N) (x s)) (fun s ↦ est i a (x s)) A k) g 0) +
      1 / 3 * (act (U (fun s ↦ Lop (1 / N) (x s)) (fun s ↦ est i a (x s)) A k) g
          (0 + (3 : ℝ) • bv j 1) -
        act (U (fun s ↦ Lop (1 / N) (x s)) (fun s ↦ est i a (x s)) A k) g 0) := by
  have e : ∀ c : ℝ, c • (bv j 1 : Fin N → ℝ) = bv j c := fun c ↦ by simp [← Pi.single_smul]
  rw [slopeOp, map_add, LinearMap.add_apply, Pi.add_apply, act_mul, act_mul, map_smul,
    LinearMap.smul_apply, Pi.smul_apply, map_sub, map_sub, LinearMap.sub_apply,
    LinearMap.sub_apply, Pi.sub_apply, Pi.sub_apply, act_sh, act_sh, act_sh, act_one,
    add_zero, smul_eq_mul, one_mul, e, e]
  ring

end

end HonestForecasters
