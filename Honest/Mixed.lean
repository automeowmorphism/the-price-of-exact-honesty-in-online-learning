module

public import Honest.Compare

/-!
# Products of weights at different rates

The expansion in marked rounds for functions whose derivatives are controlled by a product of at
most three exponential weights, whose rates may differ.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N : ℕ}

/-- A product of weights `q r z i` over the pairs `(r, i)` of a list. -/
def mq (J : List (ℝ × Fin N)) (z : Fin N → ℝ) : ℝ := (J.map fun p ↦ q p.1 z p.2).prod

theorem mq_nil (z : Fin N → ℝ) : mq [] z = 1 := by simp [mq]

theorem mq_cons (p : ℝ × Fin N) (J : List (ℝ × Fin N)) (z : Fin N → ℝ) :
    mq (p :: J) z = q p.1 z p.2 * mq J z := by simp [mq]

section
variable [NeZero N] {η : ℝ}

theorem mq_pos (J : List (ℝ × Fin N)) (z : Fin N → ℝ) : 0 < mq J z := by
  induction J with
  | nil => simp [mq_nil]
  | cons p J ih => rw [mq_cons]; exact mul_pos (q_pos _ _ _) ih

theorem differentiable_mq (J : List (ℝ × Fin N)) : Differentiable ℝ (mq J) := by
  induction J with
  | nil => simp only [funext (mq_nil (N := N))]; exact differentiable_const 1
  | cons p J ih => simp only [funext (mq_cons p J)]; exact (differentiable_q p.2).mul ih

theorem D_mq (v : Fin N → ℝ) (J : List (ℝ × Fin N)) (z : Fin N → ℝ) :
    D v (mq J) z = (J.map fun p ↦ p.1 * (∑ b, q p.1 z b * v b - v p.2)).sum * mq J z := by
  induction J with
  | nil => simp [D, funext (mq_nil (N := N))]
  | cons p J ih =>
    have h1 := D_q (η := p.1) v p.2 z
    simp only [D] at ih h1 ⊢
    rw [funext (mq_cons p J), fderiv_fun_mul (differentiable_q p.2 z) (differentiable_mq J z)]
    change q p.1 z p.2 * fderiv ℝ (mq J) z v + mq J z * fderiv ℝ (fun z ↦ q p.1 z p.2) z v = _
    rw [ih, h1]
    simp only [List.map_cons, List.sum_cons]
    ring

omit [NeZero N] in
theorem D_zero (v : Fin N → ℝ) : D v (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  funext z; simp [D]

omit [NeZero N] in
theorem good_zero {d : ℕ} {c : ℕ → ℝ} {F : (Fin N → ℝ) → ℝ} (hF : ∀ z, 0 ≤ F z)
    (hc : ∀ l, 0 ≤ c l) : Good d c F fun _ ↦ 0 := by
  induction d generalizing c with
  | zero => intro z; simpa using mul_nonneg (hc 0) (hF z)
  | succ d ih =>
    refine ⟨fun z ↦ by simpa using mul_nonneg (hc 0) (hF z), differentiable_const 0,
      fun v _ ↦ ?_⟩
    rw [D_zero]; exact ih fun l ↦ hc (l + 1)

omit [NeZero N] in
theorem Good.listSum {ι : Type*} {d : ℕ} {c : ℕ → ℝ} {F : (Fin N → ℝ) → ℝ} (hF : ∀ z, 0 ≤ F z)
    (J : List ι) (g : ι → (Fin N → ℝ) → ℝ) (H : ∀ p ∈ J, Good d c F (g p)) :
    Good d (fun l ↦ J.length * c l) F fun z ↦ (J.map fun p ↦ g p z).sum := by
  induction J with
  | nil => simpa using good_zero (c := fun _ ↦ 0) hF fun _ ↦ le_rfl
  | cons p J ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    refine ((H p (by simp)).add (ih fun u hu ↦ H u (by simp [hu]))).mono hF fun l ↦ le_of_eq ?_
    push_cast; ring

theorem good_mq (hη : 0 ≤ η) (d : ℕ) (J : List (ℝ × Fin N)) (hJ : ∀ p ∈ J, p.1 ∈ Set.Icc 0 η) :
    Good d (cf η J.length) (mq J) (mq J) := by
  have hv : ∀ J : List (ℝ × Fin N), ∀ z, |mq J z| ≤ cf η J.length 0 * mq J z := fun J z ↦ by
    simp [cf, abs_of_pos (mq_pos J z)]
  induction d generalizing J with
  | zero => exact hv J
  | succ d ih =>
    refine ⟨hv J, differentiable_mq J, fun v hvv ↦ ?_⟩
    have h1 : ∀ p ∈ J, Good d (fun l ↦ 2 * η * cf η (J.length + 1) l) (mq J) fun z ↦
        p.1 * ∑ b, v b * mq ((p.1, b) :: J) z + -(p.1 * v p.2) * mq J z := by
      intro p hp
      have hp1 := hJ p hp
      have h1 := (Good.sum (c := cf η (J.length + 1)) Finset.univ v
        (fun b ↦ mq ((p.1, b) :: J)) (fun b ↦ mq ((p.1, b) :: J))
        (fun b _ ↦ hvv b) fun b _ ↦ by
          refine ih ((p.1, b) :: J) fun u hu ↦ ?_
          rcases List.mem_cons.1 hu with rfl | hu
          · exact hp1
          · exact hJ u hu).const_mul p.1
      have hF : (fun z ↦ ∑ b, mq ((p.1, b) :: J) z) = mq J := by
        funext z
        simp only [mq_cons, ← Finset.sum_mul, sum_q, one_mul]
      rw [hF] at h1
      refine (h1.add ((ih J hJ).const_mul (-(p.1 * v p.2)))).mono (fun z ↦ (mq_pos J z).le)
        fun l ↦ ?_
      rw [abs_neg, abs_mul, abs_of_nonneg hp1.1]
      have h3 := cf_le hη J.length l
      have h4 := cf_nonneg hη J.length l
      have h5 : p.1 * |v p.2| ≤ η := by
        have := mul_le_mul hp1.2 (hvv p.2) (abs_nonneg _) hη
        linarith
      have h6 := mul_le_mul h5 h3 h4 hη
      have h7 := mul_le_mul_of_nonneg_right hp1.2 (h4.trans h3)
      linarith
    have h2 := Good.listSum (fun z ↦ (mq_pos J z).le) J _ h1
    have e : D v (mq J) = fun z ↦ (J.map fun p ↦
        p.1 * ∑ b, v b * mq ((p.1, b) :: J) z + -(p.1 * v p.2) * mq J z).sum := by
      funext z
      rw [D_mq, ← List.sum_map_mul_right]
      congr 1
      refine List.map_congr_left fun p _ ↦ ?_
      simp only [mq_cons]
      have : ∑ b, v b * (q p.1 z b * mq J z) = (∑ b, q p.1 z b * v b) * mq J z := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      rw [this]; ring
    rw [e]
    refine h2.mono (fun z ↦ (mq_pos J z).le) fun l ↦ le_of_eq ?_
    rw [cf_succ]; ring

/-- The function `F` changes by bounded factors when the losses change or are averaged. -/
structure Maj (η : ℝ) (F : (Fin N → ℝ) → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ F z
  up : ∀ z v, (∀ j, v j ∈ Set.Icc (0 : ℝ) 3) → F (z + v) ≤ Real.exp (9 * η) * F z
  down : ∀ z v, (∀ j, v j ∈ Set.Icc (0 : ℝ) 1) → F z ≤ Real.exp (3 * η) * F (z + v)
  avg : ∀ {B : Op N} {x : Fin N → ℝ}, IsAvg B x → ∀ z,
    act B F z ≤ Real.exp (41 * η ^ 2) * F (z + x)

theorem mq_add_le (J : List (ℝ × Fin N)) (z v : Fin N → ℝ) : mq J (z + v) ≤
    mq J z * Real.exp (J.map fun p ↦ p.1 * (∑ m, q p.1 z m * v m - v p.2)).sum := by
  induction J with
  | nil => simp [mq_nil]
  | cons p J ih =>
    rw [mq_cons, mq_cons, List.map_cons, List.sum_cons, Real.exp_add, mul_mul_mul_comm]
    exact mul_le_mul (q_add_le p.1 z v p.2) ih (mq_pos _ _).le
      (mul_pos (q_pos _ _ _) (Real.exp_pos _)).le

omit [NeZero N] in
theorem list_sum_le (J : List (ℝ × Fin N)) (f : ℝ × Fin N → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p ∈ J, f p ≤ c) (hJ : J.length ≤ 3) : (J.map f).sum ≤ 3 * c := by
  have h1 := List.sum_le_length_nsmul (J.map f) c (by simpa using h)
  rw [List.length_map, nsmul_eq_mul] at h1
  have h2 : (J.length : ℝ) ≤ 3 := by exact_mod_cast hJ
  exact h1.trans (mul_le_mul_of_nonneg_right h2 hc)

theorem maj_mq (hη : 0 ≤ η) (J : List (ℝ × Fin N)) (hJ : ∀ p ∈ J, p.1 ∈ Set.Icc 0 η)
    (h3 : J.length ≤ 3) : Maj η (mq J) where
  nonneg z := (mq_pos J z).le
  up z v hv := by
    refine (mq_add_le J z v).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (mq_pos J z).le
    have := list_sum_le J (fun p ↦ p.1 * (∑ m, q p.1 z m * v m - v p.2)) (c := 3 * η)
      (by positivity) (fun p hp ↦ by
        have h1 := sum_q_mul_mem (η := p.1) z v hv
        have h2 := hJ p hp
        nlinarith [h1.2, (hv p.2).1, h2.1, h2.2]) h3
    linarith
  down z v hv := by
    have := mq_add_le J (z + v) (-v)
    rw [add_neg_cancel_right] at this
    refine this.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (mq_pos J _).le
    refine list_sum_le J (fun p ↦ p.1 * (∑ m, q p.1 (z + v) m * (-v) m - (-v) p.2)) (c := η)
      hη (fun p hp ↦ ?_) h3
    have h1 : 0 ≤ ∑ m, q p.1 (z + v) m * v m :=
      Finset.sum_nonneg fun m _ ↦ mul_nonneg (q_pos _ _ _).le (hv m).1
    have h2 := hJ p hp
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
    nlinarith [(hv p.2).2, h2.1, h2.2]
  avg {B x} hB z := by
    obtain ⟨n, w, v, hw, h1, hv, hm, rfl⟩ := hB
    rw [act_sum_sh]
    set z' := z + x with hz'
    have hz : ∀ c, z + v c = z' + (v c - x) := fun c ↦ by rw [hz']; abel
    let g : Fin N → ℝ := fun m ↦
      (J.map fun p ↦ p.1 * (q p.1 z' m - if m = p.2 then 1 else 0)).sum
    have hgv : ∀ v : Fin N → ℝ, ∑ m, g m * v m =
        (J.map fun p ↦ p.1 * (∑ m, q p.1 z' m * v m - v p.2)).sum := by
      intro v
      simp only [g]
      clear h3 hJ g
      induction J with
      | nil => simp
      | cons p J ih =>
        simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
        rw [ih]
        congr 1
        simp only [mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hh := avg_exp_le hw h1 hv hm g (-(3 * (3 * η))) (18 * η) (fun Y hY ↦ by
      rw [hgv]
      have hb : ∀ p ∈ J, p.1 * (∑ m, q p.1 z' m * Y m - Y p.2) ∈ Set.Icc (-(3 * η)) (3 * η) := by
        intro p hp
        have h1 := sum_q_mul_mem (η := p.1) z' Y hY
        have h2 := hY p.2
        have h3 := hJ p hp
        constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
      have hu := list_sum_le J _ (c := 3 * η) (by positivity) (fun p hp ↦ (hb p hp).2) h3
      have hl := list_sum_le J (fun p ↦ -(p.1 * (∑ m, q p.1 z' m * Y m - Y p.2))) (c := 3 * η)
        (by positivity) (fun p hp ↦ by linarith [(hb p hp).1]) h3
      rw [show (fun p : ℝ × Fin N ↦ -(p.1 * (∑ m, q p.1 z' m * Y m - Y p.2))) =
        fun p ↦ (-1) * (p.1 * (∑ m, q p.1 z' m * Y m - Y p.2)) by funext p; ring,
        List.sum_map_mul_left] at hl
      constructor <;> linarith)
    calc ∑ c, w c * mq J (z + v c)
        ≤ ∑ c, w c * (mq J z' * Real.exp (∑ m, g m * (v c m - x m))) := by
          refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ (hw c)
          rw [hz, hgv fun m ↦ v c m - x m]
          exact mq_add_le J z' _
      _ = mq J z' * ∑ c, w c * Real.exp (∑ m, g m * (v c m - x m)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
      _ ≤ mq J z' * Real.exp ((18 * η) ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hh (mq_pos _ _).le
      _ ≤ _ := by
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (mq_pos _ _).le
          nlinarith [sq_nonneg η]

end

end HonestForecasters
