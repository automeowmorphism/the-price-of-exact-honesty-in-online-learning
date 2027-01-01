module

public import Honest.Derivative

/-!
# The expansion of a product in marked rounds

`U L B A m` is the sum over all ways to mark `m` rounds of `A`, with a factor `L - B` in the
marked rounds and a factor `B` in the others. The partial sums `E` approximate `∏ L`.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N : ℕ}

/-- The terms with `m` marked rounds. -/
def U (L B : ℕ → Op N) (A : Finset ℕ) (m : ℕ) : Op N :=
  ∑ S ∈ A.powersetCard m, (∏ s ∈ S, (L s - B s)) * ∏ s ∈ A \ S, B s

/-- The terms with fewer than `r` marked rounds. -/
def E (L B : ℕ → Op N) (A : Finset ℕ) (r : ℕ) : Op N := ∑ m ∈ Finset.range r, U L B A m

section
variable (L B : ℕ → Op N) {A : Finset ℕ} {s : ℕ}

theorem U_zero (A : Finset ℕ) : U L B A 0 = ∏ s ∈ A, B s := by simp [U]

theorem U_insert (hs : s ∉ A) (m : ℕ) :
    U L B (insert s A) (m + 1) = (L s - B s) * U L B A m + B s * U L B A (m + 1) := by
  have hsub : ∀ {m S}, S ∈ A.powersetCard m → s ∉ S := fun hS h ↦
    hs ((Finset.mem_powersetCard.1 hS).1 h)
  rw [U, Finset.powersetCard_succ_insert hs, Finset.sum_union]
  · rw [add_comm, Finset.sum_image]
    · congr 1
      · rw [U, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [Finset.prod_insert (hsub hS), Finset.insert_sdiff_insert,
          Finset.sdiff_insert_of_notMem hs, mul_assoc]
      · rw [U, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [Finset.insert_sdiff_of_notMem _ (hsub hS),
          Finset.prod_insert fun h ↦ hs (Finset.mem_sdiff.1 h).1]
        ring
    · intro S hS S' hS' h
      rw [← Finset.erase_insert (hsub hS), ← Finset.erase_insert (hsub hS')]
      exact congrArg (fun R ↦ Finset.erase R s) h
  · rw [Finset.disjoint_left]
    intro S hS hS'
    obtain ⟨S', -, rfl⟩ := Finset.mem_image.1 hS'
    exact hsub hS (Finset.mem_insert_self _ _)

theorem U_insert_zero (hs : s ∉ A) : U L B (insert s A) 0 = B s * U L B A 0 := by
  rw [U_zero, U_zero, Finset.prod_insert hs]

theorem E_succ (A : Finset ℕ) (r : ℕ) : E L B A (r + 1) = E L B A r + U L B A r :=
  Finset.sum_range_succ _ _

theorem E_insert (hs : s ∉ A) (r : ℕ) :
    E L B (insert s A) (r + 1) = L s * E L B A r + B s * U L B A r := by
  induction r with
  | zero => simp [E, U_insert_zero L B hs]
  | succ r ih => rw [E_succ, ih, U_insert L B hs, E_succ]; ring

theorem E_insert' (hs : s ∉ A) (r : ℕ) :
    E L B (insert s A) (r + 1) = L s * E L B A (r + 1) - (L s - B s) * U L B A r := by
  rw [E_insert L B hs, E_succ]; ring

variable {L B} in
theorem U_congr {L' B' : ℕ → Op N} (hL : ∀ s ∈ A, L s = L' s) (hB : ∀ s ∈ A, B s = B' s)
    (m : ℕ) : U L B A m = U L' B' A m := by
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hS' := (Finset.mem_powersetCard.1 hS).1
  rw [Finset.prod_congr rfl fun s hs ↦ by rw [hL s (hS' hs), hB s (hS' hs)],
    Finset.prod_congr rfl fun s hs ↦ hB s (Finset.mem_sdiff.1 hs).1]

variable {L B} in
theorem E_congr {L' B' : ℕ → Op N} (hL : ∀ s ∈ A, L s = L' s) (hB : ∀ s ∈ A, B s = B' s)
    (r : ℕ) : E L B A r = E L' B' A r :=
  Finset.sum_congr rfl fun m _ ↦ U_congr hL hB m

end

/-! ## Numerical bounds -/

/-- The cost of `m` marks. -/
def cost (η : ℝ) (m : ℕ) : ℝ :=
  (12 * Real.exp (6 * η)) ^ m * cf η 2 (2 * m) * Real.exp (2 * η) ^ m

theorem prod_two_add (l : ℕ) : ∏ i ∈ Finset.range l, ((2 : ℕ) + i : ℝ) = (l + 1).factorial := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ (l + 1)]
    push_cast; ring

theorem cost_eq (η : ℝ) (m : ℕ) :
    cost η m = (48 * Real.exp (8 * η) * η ^ 2) ^ m * (2 * m + 1).factorial := by
  rw [cost, cf, prod_two_add, pow_mul,
    show 8 * η = 6 * η + 2 * η by ring, Real.exp_add]
  rw [← mul_assoc, ← mul_pow, mul_right_comm, ← mul_pow]
  congr 2; ring

theorem cost_nonneg (η : ℝ) (m : ℕ) : 0 ≤ cost η m := by
  rw [cost_eq]; positivity

theorem choose_mul_le (T M m : ℕ) (hm : m ≤ M) :
    T.choose m * (2 * m + 1).factorial ≤ (6 * T * M) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := Nat.choose_succ_right_eq T m
    have h2 : (2 * (m + 1) + 1).factorial =
        (2 * m + 3) * ((2 * m + 2) * (2 * m + 1).factorial) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring, Nat.factorial_succ,
        show 2 * m + 2 = (2 * m + 1) + 1 by ring, Nat.factorial_succ]
    calc T.choose (m + 1) * (2 * (m + 1) + 1).factorial
        = (T.choose (m + 1) * (m + 1)) * (2 * (2 * m + 3)) * (2 * m + 1).factorial := by
          rw [h2]; ring
      _ = (T.choose m * (2 * m + 1).factorial) * ((T - m) * (2 * (2 * m + 3))) := by
          rw [h1]; ring
      _ ≤ (6 * T * M) ^ m * (T * (6 * M)) :=
          Nat.mul_le_mul (ih (by omega)) (Nat.mul_le_mul (Nat.sub_le _ _) (by omega))
      _ = _ := by rw [pow_succ]; ring

theorem mul_choose_mul_le (T k : ℕ) :
    T * (T.choose k * (2 * (k + 1) + 1).factorial) ≤ (k + 1) * (6 * T * (k + 1)) ^ (k + 1) := by
  have h1 := choose_mul_le T (k + 1) k (by omega)
  have h2 : (2 * (k + 1) + 1).factorial = (2 * k + 3) * ((2 * k + 2) * (2 * k + 1).factorial) := by
    rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by ring, Nat.factorial_succ,
      show 2 * k + 2 = (2 * k + 1) + 1 by ring, Nat.factorial_succ]
  calc T * (T.choose k * (2 * (k + 1) + 1).factorial)
      = (T.choose k * (2 * k + 1).factorial) * (T * ((2 * k + 3) * (2 * k + 2))) := by
        rw [h2]; ring
    _ ≤ (6 * T * (k + 1)) ^ k * (T * ((k + 1) * (6 * (k + 1)))) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ (by nlinarith))
    _ = _ := by rw [pow_succ]; ring

/-- The parameters are small enough for `T` rounds and `M` marks. -/
structure Small (η : ℝ) (T M : ℕ) : Prop where
  pos : 0 < η
  le : η ≤ 1 / 100
  marks : 288 * Real.exp (8 * η) * η ^ 2 * (T * M) ≤ 1 / 50
  rounds : Real.exp (18 * η ^ 2) ^ T ≤ 101 / 100

section
variable {η : ℝ} {T M : ℕ} (h : Small η T M)
include h

theorem Small.choose_cost {m n : ℕ} (hm : m ≤ M) (hn : n ≤ T) :
    n.choose m * cost η m ≤ (1 / 50) ^ m := by
  have h1 : (T.choose m * (2 * m + 1).factorial : ℝ) ≤ (6 * T * M) ^ m := by
    exact_mod_cast choose_mul_le T M m hm
  have h2 : (n.choose m : ℝ) ≤ T.choose m := by exact_mod_cast Nat.choose_le_choose m hn
  calc n.choose m * cost η m ≤ T.choose m * cost η m :=
        mul_le_mul_of_nonneg_right h2 (cost_nonneg _ _)
    _ = (48 * Real.exp (8 * η) * η ^ 2) ^ m * (T.choose m * (2 * m + 1).factorial) := by
        rw [cost_eq]; ring
    _ ≤ (48 * Real.exp (8 * η) * η ^ 2) ^ m * (6 * T * M) ^ m :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (288 * Real.exp (8 * η) * η ^ 2 * (T * M)) ^ m := by rw [← mul_pow]; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h.marks m

theorem Small.mul_choose_cost {k n : ℕ} (hk : k + 1 = M) (hn : n ≤ T) :
    T * (n.choose k * cost η (k + 1)) ≤ (k + 1) * (1 / 50) ^ (k + 1) := by
  have h1 : (T * (T.choose k * (2 * (k + 1) + 1).factorial) : ℝ) ≤
      (k + 1) * (6 * T * (k + 1)) ^ (k + 1) := by exact_mod_cast mul_choose_mul_le T k
  have h2 : (n.choose k : ℝ) ≤ T.choose k := by exact_mod_cast Nat.choose_le_choose k hn
  have hM : (M : ℝ) = k + 1 := by rw [← hk]; push_cast; ring
  calc T * (n.choose k * cost η (k + 1)) ≤ T * (T.choose k * cost η (k + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (cost_nonneg _ _)) (by positivity)
    _ = (48 * Real.exp (8 * η) * η ^ 2) ^ (k + 1) *
          (T * (T.choose k * (2 * (k + 1) + 1).factorial)) := by
        rw [cost_eq]; ring
    _ ≤ (48 * Real.exp (8 * η) * η ^ 2) ^ (k + 1) * ((k + 1) * (6 * T * (k + 1)) ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (k + 1) * (288 * Real.exp (8 * η) * η ^ 2 * (T * M)) ^ (k + 1) := by
        rw [hM, mul_left_comm, ← mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.marks _) (by positivity)

theorem Small.rounds_le {n : ℕ} (hn : n ≤ T) : Real.exp (18 * η ^ 2) ^ n ≤ 101 / 100 :=
  (pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hn).trans h.rounds

theorem Small.le_rounds {n : ℕ} (hn : n ≤ T) : 99 / 100 ≤ Real.exp (-(18 * η ^ 2)) ^ n := by
  rw [Real.exp_neg, inv_pow, le_inv_comm₀ (by norm_num) (by positivity)]
  exact (h.rounds_le hn).trans (by norm_num)

end

/-! ## Bounds for the terms -/

theorem act_prod_mono {ι : Type*} (A : Finset ι) (B : ι → Op N) (x : ι → Fin N → ℝ)
    (hB : ∀ s ∈ A, IsAvg (B s) (x s)) (f g : (Fin N → ℝ) → ℝ) (h : ∀ z, f z ≤ g z)
    (z : Fin N → ℝ) : act (∏ s ∈ A, B s) f z ≤ act (∏ s ∈ A, B s) g z := by
  classical
  induction A using Finset.induction_on generalizing z with
  | empty => simpa [act_one] using h z
  | insert s A hs ih =>
    rw [Finset.prod_insert hs, act_mul, act_mul]
    exact (hB s (Finset.mem_insert_self _ _)).mono _ _
      (ih fun u hu ↦ hB u (Finset.mem_insert_of_mem hu)) z

theorem act_smul_fun (R : Op N) (a : ℝ) (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    act R (fun z ↦ a * f z) z = a * act R f z := by
  have : (fun z ↦ a * f z) = a • f := rfl
  rw [this, map_smul]; rfl

section
variable [NeZero N] {η : ℝ} {T M : ℕ} {B : ℕ → Op N} {x : ℕ → Fin N → ℝ} {A : Finset ℕ}

/-- A bounded operator times averages. -/
theorem abs_act_mul_prod_le (hη : 0 ≤ η) (hB : ∀ s ∈ A, IsAvg (B s) (x s))
    (s : Finset (Fin N × Fin N)) (Q : Op N) {C : ℝ} (hC : 0 ≤ C)
    (hQ : ∀ z, |act Q (pr η s) z| ≤ C * pr η s z) (z : Fin N → ℝ) :
    |act (Q * ∏ s ∈ A, B s) (pr η s) z| ≤
      C * (Real.exp (18 * η ^ 2) ^ A.card * pr η s (z + ∑ s ∈ A, x s)) := by
  have h1 := act_prod_le A B x (pr η s) _ (Real.exp_pos (18 * η ^ 2)).le
    (fun u hu ↦ (hB u hu).mono) (fun u hu z ↦ (hB u hu).act_pr_le hη s z) z
  have h2 := mul_le_mul_of_nonneg_left h1 hC
  rw [act_mul, act_mul_comm, abs_le]
  constructor
  · have h3 := act_prod_mono A B x hB (fun z ↦ -C * pr η s z) (act Q (pr η s)) (fun z ↦ by
      have := (abs_le.1 (hQ z)).1; linarith) z
    rw [act_smul_fun] at h3
    linarith
  · have h3 := act_prod_mono A B x hB (act Q (pr η s)) (fun z ↦ C * pr η s z)
      (fun z ↦ (abs_le.1 (hQ z)).2) z
    rw [act_smul_fun] at h3
    linarith

theorem pr_le_shift (hη : 0 ≤ η) (hx : ∀ s ∈ A, ∀ j, x s j ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset (Fin N × Fin N)) (z : Fin N → ℝ) :
    pr η s z ≤ Real.exp (2 * η) ^ A.card * pr η s (z + ∑ s ∈ A, x s) := by
  induction A using Finset.induction_on generalizing z with
  | empty => simp
  | insert u A hu ih =>
    rw [Finset.sum_insert hu, Finset.card_insert_of_notMem hu, pow_succ, mul_assoc]
    have h1 := ih (fun v hv ↦ hx v (Finset.mem_insert_of_mem hv)) z
    have h2 := le_pr_add hη s (z + ∑ s ∈ A, x s) (x u) (hx u (Finset.mem_insert_self _ _))
    rw [show z + (x u + ∑ s ∈ A, x s) = z + ∑ s ∈ A, x s + x u by abel]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

theorem marks_le (hη : 0 ≤ η) {S : Finset ℕ} (hB : ∀ s ∈ S, IsAvg (B s) (x s))
    (s : Finset (Fin N × Fin N)) (z : Fin N → ℝ) :
    |act (∏ s ∈ S, (Lop (1 / N) (x s) - B s)) (pr η s) z| ≤
      (12 * Real.exp (6 * η)) ^ S.card * cf η 2 (2 * S.card) * pr η s z := by
  have := (marks_good (d := 0) S B x hB (pr_nonneg s) (pr_add_le hη s) (Real.exp_pos _).le
    (cf_nonneg hη 2) (good_pr hη _ s)).val z
  simpa using this

theorem mark_marks_le (hη : 0 ≤ η) {S : Finset ℕ} (hB : ∀ s ∈ S, IsAvg (B s) (x s))
    {B' : Op N} {y : Fin N → ℝ} (hB' : IsAvg B' y)
    (s : Finset (Fin N × Fin N)) (z : Fin N → ℝ) :
    |act ((Lop (1 / N) y - B') * ∏ s ∈ S, (Lop (1 / N) (x s) - B s)) (pr η s) z| ≤
      (12 * Real.exp (6 * η)) ^ (S.card + 1) * cf η 2 (2 * (S.card + 1)) * pr η s z := by
  have h1 := marks_good (d := 2) S B x hB (pr_nonneg s) (pr_add_le hη s) (Real.exp_pos _).le
    (cf_nonneg hη 2) (good_pr hη _ s)
  have h2 := (mark_good (d := 0) hB' (pr_nonneg s) (pr_add_le hη s) (Real.exp_pos _).le
    (fun l ↦ mul_nonneg (by positivity) (cf_nonneg hη 2 _)) h1.2.1 h1.2.2).val z
  rw [act_mul]
  refine h2.trans (le_of_eq ?_)
  rw [show 0 + 1 + 1 + 2 * S.card = 2 * (S.card + 1) by ring, pow_succ]
  ring

/-- The bound for the terms with `m` marks. -/
theorem abs_act_U_le (h : Small η T M) (hA : A.card ≤ T) (hB : ∀ s ∈ A, IsAvg (B s) (x s))
    (hx : ∀ s ∈ A, ∀ j, x s j ∈ Set.Icc (0 : ℝ) 1) {m : ℕ} (hm : m ≤ M)
    (s : Finset (Fin N × Fin N)) (z : Fin N → ℝ) :
    |act (U (fun s ↦ Lop (1 / N) (x s)) B A m) (pr η s) z| ≤
      101 / 100 * (1 / 50) ^ m * pr η s (z + ∑ s ∈ A, x s) := by
  have hη := h.pos.le
  set P := pr η s (z + ∑ s ∈ A, x s) with hP
  have hP0 : 0 ≤ P := pr_nonneg _ _
  rw [U, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  have key : ∀ S ∈ A.powersetCard m,
      |act ((∏ s ∈ S, (Lop (1 / N) (x s) - B s)) * ∏ s ∈ A \ S, B s) (pr η s) z| ≤
        cost η m * (101 / 100 * P) := by
    intro S hS
    obtain ⟨hSA, hcard⟩ := Finset.mem_powersetCard.1 hS
    have h1 := abs_act_mul_prod_le (A := A \ S) (B := B) (x := x) hη
      (fun u hu ↦ hB u (Finset.mem_sdiff.1 hu).1) s _
      (mul_nonneg (by positivity) (cf_nonneg hη 2 _))
      (marks_le (S := S) hη (fun u hu ↦ hB u (hSA hu)) s) z
    have h2 := pr_le_shift (A := S) (x := x) hη (fun u hu ↦ hx u (hSA hu)) s
      (z + ∑ s ∈ A \ S, x s)
    rw [add_assoc, Finset.sum_sdiff hSA, ← hP, hcard] at h2
    have h3 := h.rounds_le ((Finset.card_le_card (Finset.sdiff_subset (s := A) (t := S))).trans hA)
    rw [hcard] at h1
    refine h1.trans ?_
    calc _ ≤ (12 * Real.exp (6 * η)) ^ m * cf η 2 (2 * m) *
          (101 / 100 * (Real.exp (2 * η) ^ m * P)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h3 h2 (pr_nonneg _ _) (by norm_num))
            (mul_nonneg (by positivity) (cf_nonneg hη 2 _))
      _ = _ := by rw [cost]; ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum key).trans ?_)
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, ← mul_assoc]
  calc _ ≤ (1 / 50 : ℝ) ^ m * (101 / 100 * P) :=
        mul_le_mul_of_nonneg_right (h.choose_cost hm hA) (by positivity)
    _ = _ := by ring

/-- The bound for `k` marks and one more in another round. -/
theorem abs_act_mark_U_le (h : Small η T M) (hA : A.card ≤ T) (hB : ∀ s ∈ A, IsAvg (B s) (x s))
    (hx : ∀ s ∈ A, ∀ j, x s j ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} {B' : Op N} {y : Fin N → ℝ}
    (hB' : IsAvg B' y) (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset (Fin N × Fin N)) (z : Fin N → ℝ) :
    |act ((Lop (1 / N) y - B') * U (fun s ↦ Lop (1 / N) (x s)) B A k) (pr η s) z| ≤
      A.card.choose k * cost η (k + 1) * (101 / 100 * pr η s (z + (y + ∑ s ∈ A, x s))) := by
  have hη := h.pos.le
  set P := pr η s (z + (y + ∑ s ∈ A, x s)) with hP
  have hP0 : 0 ≤ P := pr_nonneg _ _
  rw [U, Finset.mul_sum, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  have key : ∀ S ∈ A.powersetCard k,
      |act ((Lop (1 / N) y - B') *
        ((∏ s ∈ S, (Lop (1 / N) (x s) - B s)) * ∏ s ∈ A \ S, B s)) (pr η s) z| ≤
        cost η (k + 1) * (101 / 100 * P) := by
    intro S hS
    obtain ⟨hSA, hcard⟩ := Finset.mem_powersetCard.1 hS
    have h1 := abs_act_mul_prod_le (A := A \ S) (B := B) (x := x) hη
      (fun u hu ↦ hB u (Finset.mem_sdiff.1 hu).1) s _
      (mul_nonneg (by positivity) (cf_nonneg hη 2 _))
      (mark_marks_le (S := S) hη (fun u hu ↦ hB u (hSA hu)) hB' s) z
    have h2 := pr_le_shift (A := S) (x := x) hη (fun u hu ↦ hx u (hSA hu)) s
      (z + ∑ s ∈ A \ S, x s)
    have h4 := le_pr_add hη s (z + ∑ s ∈ A, x s) y hy
    rw [show z + ∑ s ∈ A, x s + y = z + (y + ∑ s ∈ A, x s) by abel, ← hP] at h4
    rw [add_assoc, Finset.sum_sdiff hSA, hcard] at h2
    have h5 := h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    have h3 := h.rounds_le ((Finset.card_le_card (Finset.sdiff_subset (s := A) (t := S))).trans hA)
    rw [hcard] at h1
    rw [← mul_assoc (Lop (1 / N) y - B')]
    refine h1.trans ?_
    calc _ ≤ (12 * Real.exp (6 * η)) ^ (k + 1) * cf η 2 (2 * (k + 1)) *
          (101 / 100 * (Real.exp (2 * η) ^ k * (Real.exp (2 * η) * P))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h3 h5 (pr_nonneg _ _) (by norm_num))
            (mul_nonneg (by positivity) (cf_nonneg hη 2 _))
      _ = _ := by rw [cost]; ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum key).trans ?_)
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, ← mul_assoc]

theorem sum_geom_le (r : ℕ) : ∑ m ∈ Finset.range r, (1 / 50 : ℝ) ^ (m + 1) ≤ 1 / 49 := by
  have h : ∑ m ∈ Finset.range r, (1 / 50 : ℝ) ^ (m + 1) = (1 - (1 / 50) ^ r) / 49 := by
    induction r with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; ring
  rw [h]
  have : (0 : ℝ) ≤ (1 / 50) ^ r := by positivity
  linarith

/-- The partial sums are close to the exponential weights. -/
theorem act_E_mem (h : Small η T M) (hA : A.card ≤ T) (hB : ∀ s ∈ A, IsAvg (B s) (x s))
    (hx : ∀ s ∈ A, ∀ j, x s j ∈ Set.Icc (0 : ℝ) 1) {r : ℕ} (hr : r ≤ M)
    (s : Finset (Fin N × Fin N)) (z : Fin N → ℝ) :
    act (E (fun s ↦ Lop (1 / N) (x s)) B A (r + 1)) (pr η s) z ∈
      Set.Icc (96 / 100 * pr η s (z + ∑ s ∈ A, x s)) (104 / 100 * pr η s (z + ∑ s ∈ A, x s)) := by
  have hη := h.pos.le
  set P := pr η s (z + ∑ s ∈ A, x s) with hP
  have hP0 : 0 ≤ P := pr_nonneg _ _
  have h1 := act_prod_le A B x (pr η s) _ (Real.exp_pos (18 * η ^ 2)).le
    (fun u hu ↦ (hB u hu).mono) (fun u hu z ↦ (hB u hu).act_pr_le hη s z) z
  have h2 := le_act_prod A B x (pr η s) _ (Real.exp_pos (-(18 * η ^ 2))).le
    (fun u hu ↦ (hB u hu).mono) (fun u hu z ↦ (hB u hu).le_act_pr hη s z) z
  have h1' := h1.trans (mul_le_mul_of_nonneg_right (h.rounds_le hA) hP0)
  have h2' := (mul_le_mul_of_nonneg_right (h.le_rounds hA) hP0).trans h2
  rw [E, Finset.sum_range_succ', U_zero, map_add, LinearMap.add_apply, Pi.add_apply, map_sum,
    LinearMap.sum_apply, Finset.sum_apply]
  have h3 : |∑ m ∈ Finset.range r,
      act (U (fun s ↦ Lop (1 / N) (x s)) B A (m + 1)) (pr η s) z| ≤ 101 / 100 * (1 / 49) * P := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ m ∈ Finset.range r, 101 / 100 * (1 / 50) ^ (m + 1) * P :=
          Finset.sum_le_sum fun m hm ↦
            abs_act_U_le h hA hB hx (by have := Finset.mem_range.1 hm; omega) s z
      _ = 101 / 100 * (∑ m ∈ Finset.range r, (1 / 50 : ℝ) ^ (m + 1)) * P := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sum_geom_le r) (by norm_num)) hP0
  have h4 := abs_le.1 h3
  constructor <;> linarith [h4.1, h4.2]

end

end HonestForecasters
