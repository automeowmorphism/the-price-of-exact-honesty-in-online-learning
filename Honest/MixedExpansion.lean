module

public import Honest.Mixed

/-!
# The expansion for products at different rates
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N : ℕ} {η a σ C : ℝ} {T M k : ℕ} {F g : (Fin N → ℝ) → ℝ}

/-- The bound on the derivatives of order `l`. -/
def gc (a C : ℝ) (l : ℕ) : ℝ := C * a ^ l * ((l + 2).factorial / 2)

theorem gc_nonneg (ha : 0 ≤ a) (hC : 0 ≤ C) (l : ℕ) : 0 ≤ gc a C l := by unfold gc; positivity

theorem gc_zero : gc a C 0 = C := by simp [gc]

/-- All derivatives of `g` are controlled by `F`. -/
def Dom (a C : ℝ) (F g : (Fin N → ℝ) → ℝ) : Prop := ∀ d, Good d (gc a C) F g

theorem prod_three_add (l : ℕ) : ∏ i ∈ Finset.range l, ((3 : ℕ) + i : ℝ) =
    (l + 2).factorial / 2 := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ (l + 2)]
    push_cast; ring

theorem dom_mq [NeZero N] (hη : 0 ≤ η) (J : List (ℝ × Fin N)) (hJ : ∀ p ∈ J, p.1 ∈ Set.Icc 0 η)
    (h3 : J.length ≤ 3) : Dom (2 * η) 1 (mq J) (mq J) := fun d ↦ by
  refine (good_mq hη d J hJ).mono (fun z ↦ (mq_pos J z).le) fun l ↦ ?_
  have h : ∀ r ≤ 3, cf η r l ≤ cf η 3 l := fun r hr ↦ by
    induction hr using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ r hr ih => exact (cf_le hη r l).trans ih
  refine (h _ h3).trans (le_of_eq ?_)
  rw [cf, prod_three_add, gc, one_mul]

theorem Dom.val (H : Dom a C F g) (z : Fin N → ℝ) : |g z| ≤ C * F z := by
  simpa [gc_zero] using (H 0).val z

theorem Dom.diff (H : Dom a C F g) : Differentiable ℝ g := (H 1).2.1

theorem Dom.add {h : (Fin N → ℝ) → ℝ} {C' : ℝ} (H : Dom a C F g) (H' : Dom a C' F h)
    (hF : ∀ z, 0 ≤ F z) : Dom a (C + C') F fun z ↦ g z + h z := fun d ↦
  ((H d).add (H' d)).mono hF fun l ↦ le_of_eq (by simp only [gc]; ring)

theorem Dom.const_mul (H : Dom a C F g) (b : ℝ) (hF : ∀ z, 0 ≤ F z) :
    Dom a (|b| * C) F fun z ↦ b * g z := fun d ↦
  ((H d).const_mul b).mono hF fun l ↦ le_of_eq (by simp only [gc]; ring)

theorem Good.mono_fun {d : ℕ} {c : ℕ → ℝ} {F' : (Fin N → ℝ) → ℝ} (H : Good d c F g)
    (hc : ∀ l, 0 ≤ c l) (h : ∀ z, F z ≤ F' z) : Good d c F' g := by
  induction d generalizing c g with
  | zero => exact fun z ↦ (H z).trans (mul_le_mul_of_nonneg_left (h z) (hc 0))
  | succ d ih =>
    exact ⟨fun z ↦ (H.1 z).trans (mul_le_mul_of_nonneg_left (h z) (hc 0)), H.2.1,
      fun v hv ↦ ih (H.2.2 v hv) fun l ↦ hc (l + 1)⟩

/-- A larger majorant. -/
theorem Dom.mono {F' : (Fin N → ℝ) → ℝ} {K : ℝ} (H : Dom a C F g) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (h : ∀ z, F z ≤ K * F' z) (hF' : ∀ z, 0 ≤ F' z) : Dom a (C * K) F' g := by
  intro d
  have key : ∀ (d : ℕ) (c : ℕ → ℝ) (g : (Fin N → ℝ) → ℝ), (∀ l, 0 ≤ c l) → Good d c F g →
      Good d (fun l ↦ K * c l) F' g := by
    intro d
    induction d with
    | zero =>
      intro c g hc H z
      calc _ ≤ c 0 * F z := H z
        _ ≤ c 0 * (K * F' z) := mul_le_mul_of_nonneg_left (h z) (hc 0)
        _ = _ := by ring
    | succ d ih =>
      intro c g hc H
      refine ⟨fun z ↦ ?_, H.2.1, fun v hv ↦ ih _ _ (fun l ↦ hc (l + 1)) (H.2.2 v hv)⟩
      calc _ ≤ c 0 * F z := H.1 z
        _ ≤ c 0 * (K * F' z) := mul_le_mul_of_nonneg_left (h z) (hc 0)
        _ = _ := by ring
  exact (key d _ g (gc_nonneg ha hC) (H d)).mono hF' fun l ↦ le_of_eq (by simp only [gc]; ring)

/-! ## Numerical bounds -/

/-- The parameters are small enough for `T` rounds and `M` marks. -/
structure Tiny (η a : ℝ) (T M : ℕ) (σ : ℝ) : Prop where
  eta : 0 ≤ η
  rate : 0 ≤ a
  marks : 144 * Real.exp (12 * η) * a ^ 2 * (T * M) ≤ σ
  le : σ ≤ 1 / 50
  rounds : Real.exp (41 * η ^ 2) ^ T ≤ 101 / 100

/-- The cost of `m` marks. -/
def mcost (η a : ℝ) (m : ℕ) : ℝ :=
  (12 * Real.exp (12 * η) * a ^ 2) ^ m * ((2 * m + 2).factorial / 2)

theorem mcost_eq (η a : ℝ) (m : ℕ) : (12 * Real.exp (9 * η)) ^ m * gc a C (2 * m) *
    Real.exp (3 * η) ^ m = C * mcost η a m := by
  rw [mcost, gc, pow_mul, show 12 * η = 9 * η + 3 * η by ring, Real.exp_add]
  simp only [mul_pow]; ring

theorem mcost_nonneg (η a : ℝ) (m : ℕ) : 0 ≤ mcost η a m := by unfold mcost; positivity

theorem choose_mul_le' (T M m : ℕ) (hm : m ≤ M) :
    T.choose m * (2 * m + 2).factorial ≤ 2 * (12 * T * M) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := Nat.choose_succ_right_eq T m
    have h2 : (2 * (m + 1) + 2).factorial =
        (2 * (m + 2)) * ((2 * m + 3) * (2 * m + 2).factorial) := by
      rw [show 2 * (m + 1) + 2 = (2 * m + 3) + 1 by ring, Nat.factorial_succ,
        show 2 * m + 3 = (2 * m + 2) + 1 by ring, Nat.factorial_succ]
      ring
    have h3 : 2 * (m + 2) * (2 * m + 3) ≤ (m + 1) * (12 * M) := by nlinarith
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < m + 1 from Nat.succ_pos m)
    calc (m + 1) * (T.choose (m + 1) * (2 * (m + 1) + 2).factorial)
        = (T.choose (m + 1) * (m + 1)) * (2 * (m + 2) * (2 * m + 3)) * (2 * m + 2).factorial := by
          rw [h2]; ring
      _ = (T.choose m * (2 * m + 2).factorial) * ((T - m) * (2 * (m + 2) * (2 * m + 3))) := by
          rw [h1]; ring
      _ ≤ (2 * (12 * T * M) ^ m) * (T * ((m + 1) * (12 * M))) :=
          Nat.mul_le_mul (ih (by omega)) (Nat.mul_le_mul (Nat.sub_le _ _) h3)
      _ = _ := by rw [pow_succ]; ring

theorem mul_choose_mul_le' (T k : ℕ) :
    T * (T.choose k * (2 * (k + 1) + 2).factorial) ≤
      (k + 1) * (2 * (12 * T * (k + 1)) ^ (k + 1)) := by
  have h1 := choose_mul_le' T (k + 1) k (by omega)
  have h2 : (2 * (k + 1) + 2).factorial =
      (2 * (k + 2)) * ((2 * k + 3) * (2 * k + 2).factorial) := by
    rw [show 2 * (k + 1) + 2 = (2 * k + 3) + 1 by ring, Nat.factorial_succ,
      show 2 * k + 3 = (2 * k + 2) + 1 by ring, Nat.factorial_succ]
    ring
  calc T * (T.choose k * (2 * (k + 1) + 2).factorial)
      = (T.choose k * (2 * k + 2).factorial) * (T * (2 * (k + 2) * (2 * k + 3))) := by
        rw [h2]; ring
    _ ≤ (2 * (12 * T * (k + 1)) ^ k) * (T * ((k + 1) * (12 * (k + 1)))) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_left _ (by nlinarith))
    _ = _ := by rw [pow_succ]; ring

section
variable (h : Tiny η a T M σ)
include h

theorem Tiny.sigma_nonneg : 0 ≤ σ := le_trans (by positivity) h.marks

theorem Tiny.mono {M' : ℕ} (hM : M' ≤ M) : Tiny η a T M' σ :=
  ⟨h.eta, h.rate, le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by exact_mod_cast hM) (by positivity)) (by positivity)) h.marks, h.le, h.rounds⟩

theorem Tiny.choose_cost {m n : ℕ} (hm : m ≤ M) (hn : n ≤ T) :
    n.choose m * mcost η a m ≤ σ ^ m := by
  have h1 : (T.choose m * (2 * m + 2).factorial : ℝ) ≤ 2 * (12 * T * M) ^ m := by
    exact_mod_cast choose_mul_le' T M m hm
  have h2 : (n.choose m : ℝ) ≤ T.choose m := by exact_mod_cast Nat.choose_le_choose m hn
  calc n.choose m * mcost η a m ≤ T.choose m * mcost η a m :=
        mul_le_mul_of_nonneg_right h2 (mcost_nonneg _ _ _)
    _ = (12 * Real.exp (12 * η) * a ^ 2) ^ m / 2 * (T.choose m * (2 * m + 2).factorial) := by
        rw [mcost]; ring
    _ ≤ (12 * Real.exp (12 * η) * a ^ 2) ^ m / 2 * (2 * (12 * T * M) ^ m) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (144 * Real.exp (12 * η) * a ^ 2 * (T * M)) ^ m := by
        rw [show 144 * Real.exp (12 * η) * a ^ 2 * (T * M) =
          (12 * Real.exp (12 * η) * a ^ 2) * (12 * T * M) by ring, mul_pow _ (12 * T * M : ℝ)]
        ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h.marks m

theorem Tiny.mul_choose_cost {n : ℕ} (hk : k + 1 ≤ M) (hn : n ≤ T) :
    T * (n.choose k * mcost η a (k + 1)) ≤ (k + 1) * σ ^ (k + 1) := by
  have h' := h.mono hk
  have h1 : (T * (T.choose k * (2 * (k + 1) + 2).factorial) : ℝ) ≤
      (k + 1) * (2 * (12 * T * (k + 1)) ^ (k + 1)) := by exact_mod_cast mul_choose_mul_le' T k
  have h2 : (n.choose k : ℝ) ≤ T.choose k := by exact_mod_cast Nat.choose_le_choose k hn
  calc T * (n.choose k * mcost η a (k + 1)) ≤ T * (T.choose k * mcost η a (k + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (mcost_nonneg _ _ _))
          (by positivity)
    _ = (12 * Real.exp (12 * η) * a ^ 2) ^ (k + 1) / 2 *
          (T * (T.choose k * (2 * (k + 1) + 2).factorial)) := by
        rw [mcost]; ring
    _ ≤ (12 * Real.exp (12 * η) * a ^ 2) ^ (k + 1) / 2 *
          ((k + 1) * (2 * (12 * T * (k + 1)) ^ (k + 1))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (k + 1) * (144 * Real.exp (12 * η) * a ^ 2 * (T * (k + 1 : ℕ))) ^ (k + 1) := by
        rw [show 144 * Real.exp (12 * η) * a ^ 2 * (T * (k + 1 : ℕ)) =
          (12 * Real.exp (12 * η) * a ^ 2) * (12 * T * (k + 1)) by push_cast; ring,
          mul_pow _ (12 * T * (k + 1) : ℝ)]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h'.marks _)
        (by positivity)

theorem Tiny.rounds_le {n : ℕ} (hn : n ≤ T) : Real.exp (41 * η ^ 2) ^ n ≤ 101 / 100 :=
  (pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hn).trans h.rounds

end

/-! ## Bounds for the terms -/

section
variable [NeZero N] {B : ℕ → Op N} {x : ℕ → Fin N → ℝ} {A : Finset ℕ}

omit [NeZero N] in
theorem Maj.act_mul_prod_le (hF : Maj η F) (hB : ∀ s ∈ A, IsAvg (B s) (x s)) (Q : Op N) {C : ℝ}
    (hC : 0 ≤ C) (hQ : ∀ z, |act Q g z| ≤ C * F z) (z : Fin N → ℝ) :
    |act (Q * ∏ s ∈ A, B s) g z| ≤
      C * (Real.exp (41 * η ^ 2) ^ A.card * F (z + ∑ s ∈ A, x s)) := by
  have h1 := act_prod_le A B x F _ (Real.exp_pos (41 * η ^ 2)).le
    (fun u hu ↦ (hB u hu).mono) (fun u hu z ↦ hF.avg (hB u hu) z) z
  have h2 := mul_le_mul_of_nonneg_left h1 hC
  rw [act_mul, act_mul_comm, abs_le]
  constructor
  · have h3 := act_prod_mono A B x hB (fun z ↦ -C * F z) (act Q g) (fun z ↦ by
      have := (abs_le.1 (hQ z)).1; linarith) z
    rw [act_smul_fun] at h3
    linarith
  · have h3 := act_prod_mono A B x hB (act Q g) (fun z ↦ C * F z)
      (fun z ↦ (abs_le.1 (hQ z)).2) z
    rw [act_smul_fun] at h3
    linarith

omit [NeZero N] in
theorem Maj.le_shift (hF : Maj η F) (hx : ∀ s ∈ A, ∀ j, x s j ∈ Set.Icc (0 : ℝ) 1)
    (z : Fin N → ℝ) : F z ≤ Real.exp (3 * η) ^ A.card * F (z + ∑ s ∈ A, x s) := by
  induction A using Finset.induction_on generalizing z with
  | empty => simp
  | insert u A hu ih =>
    rw [Finset.sum_insert hu, Finset.card_insert_of_notMem hu, pow_succ, mul_assoc]
    have h1 := ih (fun v hv ↦ hx v (Finset.mem_insert_of_mem hv)) z
    have h2 := hF.down (z + ∑ s ∈ A, x s) (x u) (hx u (Finset.mem_insert_self _ _))
    rw [show z + (x u + ∑ s ∈ A, x s) = z + ∑ s ∈ A, x s + x u by abel]
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

theorem Dom.marks_le (hF : Maj η F) (H : Dom a C F g) (ha : 0 ≤ a) (hC : 0 ≤ C) {S : Finset ℕ}
    (hB : ∀ s ∈ S, IsAvg (B s) (x s)) (z : Fin N → ℝ) :
    |act (∏ s ∈ S, (Lop (1 / N) (x s) - B s)) g z| ≤
      (12 * Real.exp (9 * η)) ^ S.card * gc a C (2 * S.card) * F z := by
  have := (marks_good (d := 0) S B x hB hF.nonneg hF.up (Real.exp_pos _).le
    (gc_nonneg ha hC) (H _)).val z
  simpa using this

theorem Dom.mark_marks_le (hF : Maj η F) (H : Dom a C F g) (ha : 0 ≤ a) (hC : 0 ≤ C)
    {S : Finset ℕ} (hB : ∀ s ∈ S, IsAvg (B s) (x s)) {B' : Op N} {y : Fin N → ℝ}
    (hB' : IsAvg B' y) (z : Fin N → ℝ) :
    |act ((Lop (1 / N) y - B') * ∏ s ∈ S, (Lop (1 / N) (x s) - B s)) g z| ≤
      (12 * Real.exp (9 * η)) ^ (S.card + 1) * gc a C (2 * (S.card + 1)) * F z := by
  have h1 := marks_good (d := 2) S B x hB hF.nonneg hF.up (Real.exp_pos _).le
    (gc_nonneg ha hC) (H _)
  have h2 := (mark_good (d := 0) hB' hF.nonneg hF.up (Real.exp_pos _).le
    (fun l ↦ mul_nonneg (by positivity) (gc_nonneg ha hC _)) h1.2.1 h1.2.2).val z
  rw [act_mul]
  refine h2.trans (le_of_eq ?_)
  rw [show 0 + 1 + 1 + 2 * S.card = 2 * (S.card + 1) by ring, pow_succ]
  ring

/-- The bound for the terms with `m` marks. -/
theorem Dom.act_U_le (H : Dom a C F g) (hF : Maj η F) (hC : 0 ≤ C) (h : Tiny η a T M σ)
    (hA : A.card ≤ T) (hB : ∀ s ∈ A, IsAvg (B s) (x s))
    (hx : ∀ s ∈ A, ∀ j, x s j ∈ Set.Icc (0 : ℝ) 1) {m : ℕ} (hm : m ≤ M) (z : Fin N → ℝ) :
    |act (U (fun s ↦ Lop (1 / N) (x s)) B A m) g z| ≤
      101 / 100 * C * σ ^ m * F (z + ∑ s ∈ A, x s) := by
  set P := F (z + ∑ s ∈ A, x s) with hP
  have hP0 : 0 ≤ P := hF.nonneg _
  rw [U, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  have key : ∀ S ∈ A.powersetCard m,
      |act ((∏ s ∈ S, (Lop (1 / N) (x s) - B s)) * ∏ s ∈ A \ S, B s) g z| ≤
        mcost η a m * (101 / 100 * C * P) := by
    intro S hS
    obtain ⟨hSA, hcard⟩ := Finset.mem_powersetCard.1 hS
    have h1 := hF.act_mul_prod_le (A := A \ S) (B := B) (x := x)
      (fun u hu ↦ hB u (Finset.mem_sdiff.1 hu).1) _
      (mul_nonneg (by positivity) (gc_nonneg h.rate hC _))
      (H.marks_le hF h.rate hC (S := S) fun u hu ↦ hB u (hSA hu)) z
    have h2 := hF.le_shift (A := S) (x := x) (fun u hu ↦ hx u (hSA hu)) (z + ∑ s ∈ A \ S, x s)
    rw [add_assoc, Finset.sum_sdiff hSA, ← hP, hcard] at h2
    have h3 := h.rounds_le ((Finset.card_le_card (Finset.sdiff_subset (s := A) (t := S))).trans hA)
    rw [hcard] at h1
    refine h1.trans ?_
    calc _ ≤ (12 * Real.exp (9 * η)) ^ m * gc a C (2 * m) *
          (101 / 100 * (Real.exp (3 * η) ^ m * P)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h3 h2 (hF.nonneg _) (by norm_num))
            (mul_nonneg (by positivity) (gc_nonneg h.rate hC _))
      _ = (12 * Real.exp (9 * η)) ^ m * gc a C (2 * m) * Real.exp (3 * η) ^ m *
          (101 / 100 * P) := by ring
      _ = _ := by rw [mcost_eq]; ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum key).trans ?_)
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, ← mul_assoc]
  calc _ ≤ σ ^ m * (101 / 100 * C * P) :=
        mul_le_mul_of_nonneg_right (h.choose_cost hm hA) (by positivity)
    _ = _ := by ring

/-- The bound for `k` marks and one more in another round. -/
theorem Dom.act_mark_U_le (H : Dom a C F g) (hF : Maj η F) (hC : 0 ≤ C) (h : Tiny η a T M σ)
    (hA : A.card ≤ T) (hB : ∀ s ∈ A, IsAvg (B s) (x s))
    (hx : ∀ s ∈ A, ∀ j, x s j ∈ Set.Icc (0 : ℝ) 1) {k : ℕ} {B' : Op N} {y : Fin N → ℝ}
    (hB' : IsAvg B' y) (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) (z : Fin N → ℝ) :
    |act ((Lop (1 / N) y - B') * U (fun s ↦ Lop (1 / N) (x s)) B A k) g z| ≤
      A.card.choose k * mcost η a (k + 1) * (101 / 100 * C * F (z + (y + ∑ s ∈ A, x s))) := by
  set P := F (z + (y + ∑ s ∈ A, x s)) with hP
  have hP0 : 0 ≤ P := hF.nonneg _
  rw [U, Finset.mul_sum, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  have key : ∀ S ∈ A.powersetCard k,
      |act ((Lop (1 / N) y - B') *
        ((∏ s ∈ S, (Lop (1 / N) (x s) - B s)) * ∏ s ∈ A \ S, B s)) g z| ≤
        mcost η a (k + 1) * (101 / 100 * C * P) := by
    intro S hS
    obtain ⟨hSA, hcard⟩ := Finset.mem_powersetCard.1 hS
    have h1 := hF.act_mul_prod_le (A := A \ S) (B := B) (x := x)
      (fun u hu ↦ hB u (Finset.mem_sdiff.1 hu).1) _
      (mul_nonneg (by positivity) (gc_nonneg h.rate hC _))
      (H.mark_marks_le hF h.rate hC (S := S) (fun u hu ↦ hB u (hSA hu)) hB') z
    have h2 := hF.le_shift (A := S) (x := x) (fun u hu ↦ hx u (hSA hu)) (z + ∑ s ∈ A \ S, x s)
    have h4 := hF.down (z + ∑ s ∈ A, x s) y hy
    rw [show z + ∑ s ∈ A, x s + y = z + (y + ∑ s ∈ A, x s) by abel, ← hP] at h4
    rw [add_assoc, Finset.sum_sdiff hSA, hcard] at h2
    have h5 := h2.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    have h3 := h.rounds_le ((Finset.card_le_card (Finset.sdiff_subset (s := A) (t := S))).trans hA)
    rw [hcard] at h1
    rw [← mul_assoc (Lop (1 / N) y - B')]
    refine h1.trans ?_
    calc _ ≤ (12 * Real.exp (9 * η)) ^ (k + 1) * gc a C (2 * (k + 1)) *
          (101 / 100 * (Real.exp (3 * η) ^ k * (Real.exp (3 * η) * P))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h3 h5 (hF.nonneg _) (by norm_num))
            (mul_nonneg (by positivity) (gc_nonneg h.rate hC _))
      _ = (12 * Real.exp (9 * η)) ^ (k + 1) * gc a C (2 * (k + 1)) *
          Real.exp (3 * η) ^ (k + 1) * (101 / 100 * P) := by ring
      _ = _ := by rw [mcost_eq]; ring
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum key).trans ?_)
  rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, ← mul_assoc]

/-- Two families of averages with the same means give nearly the same partial sums. -/
theorem Dom.act_E_sub_le (H : Dom a C F g) (hF : Maj η F) (hC : 0 ≤ C) (h : Tiny η a T M σ)
    (hk : k + 1 ≤ M) (hA : A.card ≤ T) {P Q : ℕ → Op N}
    (hP : ∀ s ∈ A, IsAvg (P s) (x s)) (hQ : ∀ s ∈ A, IsAvg (Q s) (x s))
    (hx : ∀ s ∈ A, ∀ j, x s j ∈ Set.Icc (0 : ℝ) 1) (z : Fin N → ℝ) :
    |act (E (fun s ↦ Lop (1 / N) (x s)) P A (k + 1)) g z -
      act (E (fun s ↦ Lop (1 / N) (x s)) Q A (k + 1)) g z| ≤
      101 / 50 * C * ((k + 1) * σ ^ (k + 1)) * F (z + ∑ s ∈ A, x s) := by
  set L : ℕ → Op N := fun s ↦ Lop (1 / N) (x s) with hL
  set G := F (z + ∑ s ∈ A, x s) with hG
  have hG0 : 0 ≤ G := hF.nonneg _
  let B : Finset ℕ → ℕ → Op N := fun D s ↦ if s ∈ D then P s else Q s
  have hB : ∀ D, ∀ s ∈ A, IsAvg (B D s) (x s) := fun D s hs ↦ by
    simp only [B]; split_ifs
    · exact hP s hs
    · exact hQ s hs
  have key : ∀ D ⊆ A, |act (E L (B D) A (k + 1)) g z - act (E L Q A (k + 1)) g z| ≤
      D.card * (2 * ((A.card - 1).choose k * mcost η a (k + 1) * (101 / 100 * C * G))) := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _; simp [B]
    | insert t D ht ih =>
      intro hD
      have htA := hD (Finset.mem_insert_self _ _)
      have h1 := ih fun u hu ↦ hD (Finset.mem_insert_of_mem hu)
      have hc : (A.erase t).card = A.card - 1 := Finset.card_erase_of_mem htA
      have h0 : ∀ D', act (E L (B D') A (k + 1)) g z =
          act (L t * E L (B D') (A.erase t) k + B D' t * U L (B D') (A.erase t) k) g z := by
        intro D'
        rw [← E_insert L (B D') (Finset.notMem_erase t A), Finset.insert_erase htA]
      have hcongr : ∀ u ∈ A.erase t, B (insert t D) u = B D u := fun u hu ↦ by
        simp [B, Finset.mem_insert, Finset.ne_of_mem_erase hu]
      have hbt : B (insert t D) t = P t := by simp [B]
      have hbt' : B D t = Q t := by simp [B, ht]
      have hd : act (E L (B (insert t D)) A (k + 1)) g z - act (E L (B D) A (k + 1)) g z =
          act ((L t - Q t) * U L (B D) (A.erase t) k) g z -
            act ((L t - P t) * U L (B D) (A.erase t) k) g z := by
        rw [h0, h0, hbt, hbt', E_congr (fun _ _ ↦ rfl) hcongr, U_congr (fun _ _ ↦ rfl) hcongr,
          ← Pi.sub_apply, ← LinearMap.sub_apply, ← map_sub, ← Pi.sub_apply, ← LinearMap.sub_apply,
          ← map_sub]
        exact congrArg (fun R ↦ act R g z) (by ring)
      have hm : ∀ {B' : Op N}, IsAvg B' (x t) →
          |act ((L t - B') * U L (B D) (A.erase t) k) g z| ≤
            (A.card - 1).choose k * mcost η a (k + 1) * (101 / 100 * C * G) := fun hB' ↦ by
        have := H.act_mark_U_le hF hC (A := A.erase t) (k := k) h
          ((Finset.card_erase_le).trans hA) (fun u hu ↦ hB D u (Finset.mem_of_mem_erase hu))
          (fun u hu ↦ hx u (Finset.mem_of_mem_erase hu)) hB' (hx t htA) z
        rwa [Finset.add_sum_erase _ _ htA, hc] at this
      have h2 := hm (hQ t htA)
      have h3 := hm (hP t htA)
      rw [Finset.card_insert_of_notMem ht]
      have e : act (E L (B (insert t D)) A (k + 1)) g z - act (E L Q A (k + 1)) g z =
          (act (E L (B (insert t D)) A (k + 1)) g z - act (E L (B D) A (k + 1)) g z) +
          (act (E L (B D) A (k + 1)) g z - act (E L Q A (k + 1)) g z) := by ring
      rw [e, hd]
      refine (abs_add_le _ _).trans ?_
      have h4 := abs_sub (act ((L t - Q t) * U L (B D) (A.erase t) k) g z)
        (act ((L t - P t) * U L (B D) (A.erase t) k) g z)
      push_cast
      linarith
  have h1 := key A subset_rfl
  rw [E_congr (B' := P) (fun _ _ ↦ rfl) fun s hs ↦ by simp [B, hs]] at h1
  refine h1.trans ?_
  have h2 := h.mul_choose_cost (k := k) (n := A.card - 1) hk (by omega)
  have h3 : (A.card : ℝ) ≤ T := by exact_mod_cast hA
  have h4 : 0 ≤ (A.card - 1).choose k * mcost η a (k + 1) :=
    mul_nonneg (by positivity) (mcost_nonneg _ _ _)
  calc A.card * (2 * ((A.card - 1).choose k * mcost η a (k + 1) * (101 / 100 * C * G)))
      = (A.card * ((A.card - 1).choose k * mcost η a (k + 1))) * (101 / 50 * C * G) := by ring
    _ ≤ (T * ((A.card - 1).choose k * mcost η a (k + 1))) * (101 / 50 * C * G) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 h4) (by positivity)
    _ ≤ ((k + 1) * σ ^ (k + 1)) * (101 / 50 * C * G) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

theorem sum_pow_le {σ : ℝ} (h0 : 0 ≤ σ) (h : σ ≤ 1 / 50) (r : ℕ) :
    ∑ m ∈ Finset.range r, σ ^ (m + 1) ≤ 50 / 49 * σ := by
  induction r with
  | zero => simp; linarith
  | succ r ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ _ (_ + 1), ← Finset.sum_mul]
    have := mul_le_mul ih h h0 (by positivity)
    simp only [pow_succ, pow_zero] at this ⊢
    linarith

theorem succ_mul_pow_le {σ : ℝ} (h0 : 0 ≤ σ) (h : σ ≤ 1 / 50) (r : ℕ) :
    (r + 1) * σ ^ (r + 1) ≤ σ := by
  have h1 : (r + 1 : ℝ) ≤ 2 ^ r := by exact_mod_cast Nat.lt_two_pow_self (n := r)
  calc (r + 1) * σ ^ (r + 1) ≤ 2 ^ r * σ ^ (r + 1) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (2 * σ) ^ r * σ := by rw [mul_pow, pow_succ]; ring
    _ ≤ 1 * σ := mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) (by linarith)) h0
    _ = σ := one_mul σ

/-- The partial sums are close to the value at the total loss. -/
theorem Dom.act_E_le (H : Dom a C F g) (hF : Maj η F) (hC : 0 ≤ C) (h : Tiny η a T M σ)
    (hk : k + 1 ≤ M) (hA : A.card ≤ T) (hB : ∀ s ∈ A, IsAvg (B s) (x s))
    (hx : ∀ s ∈ A, ∀ j, x s j ∈ Set.Icc (0 : ℝ) 1) (z : Fin N → ℝ) :
    |act (E (fun s ↦ Lop (1 / N) (x s)) B A (k + 1)) g z - g (z + ∑ s ∈ A, x s)| ≤
      4 * σ * C * F (z + ∑ s ∈ A, x s) := by
  have h1 := H.act_E_sub_le hF hC h hk hA hB (Q := fun s ↦ sh (x s) 1)
    (fun s hs ↦ isAvg_sh (hx s hs)) hx z
  have h2 : |act (E (fun s ↦ Lop (1 / N) (x s)) (fun s ↦ sh (x s) 1) A (k + 1)) g z -
      g (z + ∑ s ∈ A, x s)| ≤ 101 / 100 * C * (50 / 49 * σ) * F (z + ∑ s ∈ A, x s) := by
    rw [E, Finset.sum_range_succ', U_zero, map_add, LinearMap.add_apply, Pi.add_apply, prod_sh,
      act_sh, one_mul, add_sub_cancel_right, map_sum, LinearMap.sum_apply, Finset.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ m ∈ Finset.range k, 101 / 100 * C * σ ^ (m + 1) * F (z + ∑ s ∈ A, x s) :=
          Finset.sum_le_sum fun m hm ↦ H.act_U_le hF hC h hA
            (fun s hs ↦ isAvg_sh (hx s hs)) hx (by have := Finset.mem_range.1 hm; omega) z
      _ = 101 / 100 * C * (∑ m ∈ Finset.range k, σ ^ (m + 1)) * F (z + ∑ s ∈ A, x s) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (sum_pow_le h.sigma_nonneg h.le k) (by positivity)) (hF.nonneg _)
  have h3 := succ_mul_pow_le h.sigma_nonneg h.le k
  have h4 : 0 ≤ C * F (z + ∑ s ∈ A, x s) := mul_nonneg hC (hF.nonneg _)
  have h5 := mul_le_mul_of_nonneg_left h3 h4
  have h6 := mul_nonneg h.sigma_nonneg h4
  refine (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans ?_)
  linarith

end

end HonestForecasters
