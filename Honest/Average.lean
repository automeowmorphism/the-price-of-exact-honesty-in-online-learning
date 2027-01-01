module

public import Honest.Operators
public import Honest.Softmax

/-!
# Averages of translations with a given mean

Averaging a product of two exponential weights over a random vector with mean `x` differs from its
value at `x` by a factor of at most `exp (18 * η ^ 2)`.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N : ℕ}

/-- `B` averages over a random translation with entries in `[0, 3]` and mean `x`. -/
def IsAvg (B : Op N) (x : Fin N → ℝ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (v : Fin n → Fin N → ℝ), (∀ c, 0 ≤ w c) ∧ ∑ c, w c = 1 ∧
    (∀ c j, v c j ∈ Set.Icc (0 : ℝ) 3) ∧ (∀ j, ∑ c, w c * v c j = x j) ∧
    B = ∑ c, sh (v c) (w c)

theorem act_sum_sh {n : ℕ} (w : Fin n → ℝ) (v : Fin n → Fin N → ℝ) (f : (Fin N → ℝ) → ℝ)
    (z : Fin N → ℝ) : act (∑ c, sh (v c) (w c)) f z = ∑ c, w c * f (z + v c) := by
  simp [map_sum, LinearMap.sum_apply, Finset.sum_apply]

theorem isAvg_sh {x : Fin N → ℝ} (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) : IsAvg (sh x 1) x :=
  ⟨1, fun _ ↦ 1, fun _ ↦ x, by simp, by simp, fun _ j ↦ ⟨(hx j).1, by linarith [(hx j).2]⟩,
    by simp, by simp⟩

theorem rest_of_eq {i a j : Fin N} {x : Fin N → ℝ} (h : j = i ∨ j = a) : rest i a x j = 0 :=
  ite_eq_left h

theorem rest_of_ne {i a j : Fin N} {x : Fin N → ℝ} (h : ¬(j = i ∨ j = a)) :
    rest i a x j = x j := ite_eq_right h

theorem isAvg_est {i a : Fin N} (hia : i ≠ a) {x : Fin N → ℝ}
    (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) : IsAvg (est i a x) x := by
  refine ⟨5, ![(1 - x i) / 3, x i / 3, (1 - x a) / 3, x a / 3, 1 / 3],
    ![0, bv i 3, 0, bv a 3, (3 : ℝ) • rest i a x], fun c ↦ ?_, ?_, fun c j ↦ ?_, fun j ↦ ?_, ?_⟩
  · have h1 := hx i
    have h2 := hx a
    fin_cases c <;> simp <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · simp [Fin.sum_univ_succ]; ring
  · have h := hx j
    have hs : ∀ u : Fin N, (bv u 3 : Fin N → ℝ) j ∈ Set.Icc (0 : ℝ) 3 := by
      intro u
      by_cases hu : j = u
      · subst hu; simp
      · simp [Pi.single_eq_of_ne hu]
    fin_cases c
    · simp
    · exact hs i
    · simp
    · exact hs a
    · by_cases hj : j = i ∨ j = a
      · simp [rest_of_eq hj]
      · simp only [Fin.reduceFinMk, Matrix.cons_val, Pi.smul_apply, rest_of_ne hj, smul_eq_mul]
        constructor <;> linarith [h.1, h.2]
  · simp only [Fin.sum_univ_succ]
    by_cases h1 : j = i
    · subst h1; simp [Pi.single_eq_of_ne hia, rest_of_eq (Or.inl rfl)]
    · by_cases h2 : j = a
      · subst h2; simp [Pi.single_eq_of_ne h1, rest_of_eq (Or.inr rfl)]
      · simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, rest_of_ne (not_or.2 ⟨h1, h2⟩)]
  · simp only [est, Fin.sum_univ_succ]
    simp
    abel

theorem IsAvg.mono {B : Op N} {x : Fin N → ℝ} (hB : IsAvg B x) (f g : (Fin N → ℝ) → ℝ)
    (h : ∀ z, f z ≤ g z) (z : Fin N → ℝ) : act B f z ≤ act B g z := by
  obtain ⟨n, w, v, hw, -, -, -, rfl⟩ := hB
  rw [act_sum_sh, act_sum_sh]
  exact Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (h _) (hw c)

/-- Hoeffding's lemma for a linear function of the centred translation. -/
theorem avg_exp_le {n : ℕ} {w : Fin n → ℝ} {v : Fin n → Fin N → ℝ} {x : Fin N → ℝ}
    (hw : ∀ c, 0 ≤ w c) (h1 : ∑ c, w c = 1) (hv : ∀ c j, v c j ∈ Set.Icc (0 : ℝ) 3)
    (hm : ∀ j, ∑ c, w c * v c j = x j) (g : Fin N → ℝ) (lo L : ℝ)
    (hg : ∀ Y : Fin N → ℝ, (∀ j, Y j ∈ Set.Icc (0 : ℝ) 3) → ∑ j, g j * Y j ∈ Set.Icc lo (lo + L)) :
    ∑ c, w c * Real.exp (∑ j, g j * (v c j - x j)) ≤ Real.exp (L ^ 2 / 8) := by
  have hsub : ∀ c, ∑ j, g j * (v c j - x j) = ∑ j, g j * v c j - ∑ j, g j * x j := by
    intro c; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine sum_mul_exp_le _ _ hw h1 ?_ (lo - ∑ j, g j * x j) L fun c ↦ ?_
  · calc ∑ c, w c * ∑ j, g j * (v c j - x j)
        = ∑ j, g j * (∑ c, w c * v c j - (∑ c, w c) * x j) := by
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      _ = 0 := by simp [hm, h1]
  · have := hg _ (hv c)
    rw [hsub]
    constructor <;> linarith [this.1, this.2]

/-- If one round costs a factor, then several rounds cost its power. -/
theorem act_prod_le {ι : Type*} (A : Finset ι) (R : ι → Op N) (x : ι → Fin N → ℝ)
    (f : (Fin N → ℝ) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hmono : ∀ s ∈ A, ∀ f g : (Fin N → ℝ) → ℝ, (∀ z, f z ≤ g z) →
      ∀ z, act (R s) f z ≤ act (R s) g z)
    (h : ∀ s ∈ A, ∀ z, act (R s) f z ≤ C * f (z + x s)) (z : Fin N → ℝ) :
    act (∏ s ∈ A, R s) f z ≤ C ^ A.card * f (z + ∑ s ∈ A, x s) := by
  classical
  induction A using Finset.induction_on generalizing z with
  | empty => simp
  | insert s A hs ih =>
    rw [Finset.prod_insert hs, Finset.card_insert_of_notMem hs, Finset.sum_insert hs, act_mul]
    have ih' := ih (fun u hu ↦ hmono u (Finset.mem_insert_of_mem hu))
      (fun u hu ↦ h u (Finset.mem_insert_of_mem hu))
    set v := ∑ u ∈ A, x u with hv
    have h1 := hmono s (Finset.mem_insert_self _ _) _
      (fun z ↦ C ^ A.card * f (z + v)) ih' z
    refine h1.trans ?_
    have e1 : (fun z ↦ C ^ A.card * f (z + v)) = act (sh v (C ^ A.card)) f := by
      funext z; simp
    rw [e1, act_mul_comm, act_sh]
    have h2 := h s (Finset.mem_insert_self _ _) (z + v)
    calc C ^ A.card * act (R s) f (z + v) ≤ C ^ A.card * (C * f (z + v + x s)) :=
          mul_le_mul_of_nonneg_left h2 (pow_nonneg hC _)
      _ = _ := by rw [pow_succ, mul_assoc, show z + v + x s = z + (x s + v) by abel]

theorem le_act_prod {ι : Type*} (A : Finset ι) (R : ι → Op N) (x : ι → Fin N → ℝ)
    (f : (Fin N → ℝ) → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hmono : ∀ s ∈ A, ∀ f g : (Fin N → ℝ) → ℝ, (∀ z, f z ≤ g z) →
      ∀ z, act (R s) f z ≤ act (R s) g z)
    (h : ∀ s ∈ A, ∀ z, C * f (z + x s) ≤ act (R s) f z) (z : Fin N → ℝ) :
    C ^ A.card * f (z + ∑ s ∈ A, x s) ≤ act (∏ s ∈ A, R s) f z := by
  have key := act_prod_le A R x (-f) C hC hmono (fun s hs z ↦ by
    have := h s hs z
    rw [map_neg]
    simp only [Pi.neg_apply]
    linarith) z
  rw [map_neg] at key
  simp only [Pi.neg_apply] at key
  linarith

/-- A sum of products of two weights. -/
def pr (η : ℝ) (s : Finset (Fin N × Fin N)) (z : Fin N → ℝ) : ℝ :=
  ∑ p ∈ s, q η z p.1 * q η z p.2

theorem act_pr (R : Op N) (η : ℝ) (s : Finset (Fin N × Fin N)) (z : Fin N → ℝ) :
    act R (pr η s) z = ∑ p ∈ s, act R (fun z ↦ q η z p.1 * q η z p.2) z := by
  have : pr η s = ∑ p ∈ s, fun z ↦ q η z p.1 * q η z p.2 := by
    funext z; simp [pr, Finset.sum_apply]
  rw [this, map_sum, Finset.sum_apply]

section
variable [NeZero N] {η : ℝ}

theorem q_eq_pr (i : Fin N) :
    (fun z ↦ q η z i) = pr η ({i} ×ˢ Finset.univ) := by
  funext z
  rw [pr, Finset.sum_product]
  simp only [Finset.sum_singleton]
  rw [← Finset.mul_sum, sum_q, mul_one]

theorem pr_nonneg (s : Finset (Fin N × Fin N)) (z : Fin N → ℝ) : 0 ≤ pr η s z :=
  Finset.sum_nonneg fun p _ ↦ (mul_pos (q_pos η z p.1) (q_pos η z p.2)).le

theorem sum_q_mul_mem (z Y : Fin N → ℝ) (hY : ∀ j, Y j ∈ Set.Icc (0 : ℝ) 3) :
    ∑ m, q η z m * Y m ∈ Set.Icc (0 : ℝ) 3 := by
  constructor
  · exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (q_pos η z m).le (hY m).1
  · calc ∑ m, q η z m * Y m ≤ ∑ m, q η z m * 3 :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hY m).2 (q_pos η z m).le
      _ = 3 := by rw [← Finset.sum_mul, sum_q, one_mul]

theorem IsAvg.pair_le {B : Op N} {x : Fin N → ℝ} (hB : IsAvg B x) (hη : 0 ≤ η) (j h : Fin N)
    (z : Fin N → ℝ) : act B (fun z ↦ q η z j * q η z h) z ≤
      Real.exp (18 * η ^ 2) * (q η (z + x) j * q η (z + x) h) := by
  obtain ⟨n, w, v, hw, h1, hv, hm, rfl⟩ := hB
  rw [act_sum_sh]
  set z' := z + x with hz'
  have hz : ∀ c, z + v c = z' + (v c - x) := fun c ↦ by rw [hz']; abel
  let g : Fin N → ℝ := fun m ↦
    η * (2 * q η z' m - (if m = j then 1 else 0) - if m = h then 1 else 0)
  have hgv : ∀ v : Fin N → ℝ, ∑ m, g m * v m = η * (2 * ∑ m, q η z' m * v m - v j - v h) := by
    intro v
    simp only [g, mul_assoc, ← Finset.mul_sum, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hh := avg_exp_le hw h1 hv hm g (-(6 * η)) (12 * η) (fun Y hY ↦ by
    rw [hgv]
    have h1 := sum_q_mul_mem (η := η) z' Y hY
    have h2 := hY j
    have h3 := hY h
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2])
  calc ∑ c, w c * (q η (z + v c) j * q η (z + v c) h)
      ≤ ∑ c, w c * (q η z' j * q η z' h * Real.exp (∑ m, g m * (v c m - x m))) := by
        refine Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left ?_ (hw c)
        rw [hz, hgv (fun m ↦ v c m - x m)]
        have e := mul_le_mul (q_add_le η z' (v c - x) j) (q_add_le η z' (v c - x) h)
          (q_pos _ _ _).le (mul_pos (q_pos _ _ _) (Real.exp_pos _)).le
        refine e.trans (le_of_eq ?_)
        rw [mul_mul_mul_comm, ← Real.exp_add]
        congr 2
        simp only [Pi.sub_apply]; ring
    _ = q η z' j * q η z' h * ∑ c, w c * Real.exp (∑ m, g m * (v c m - x m)) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
    _ ≤ q η z' j * q η z' h * Real.exp ((12 * η) ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left hh (mul_pos (q_pos _ _ _) (q_pos _ _ _)).le
    _ = _ := by rw [mul_comm]; congr 2; ring

theorem IsAvg.le_pair {B : Op N} {x : Fin N → ℝ} (hB : IsAvg B x) (hη : 0 ≤ η) (j h : Fin N)
    (z : Fin N → ℝ) : Real.exp (-(18 * η ^ 2)) * (q η (z + x) j * q η (z + x) h) ≤
      act B (fun z ↦ q η z j * q η z h) z := by
  obtain ⟨n, w, v, hw, h1, hv, hm, rfl⟩ := hB
  rw [act_sum_sh]
  set z' := z + x with hz'
  have hz : ∀ c, z + v c = z' + (v c - x) := fun c ↦ by rw [hz']; abel
  let S : Fin N → Fin n → ℝ := fun j c ↦
    ∑ m, q η z' m * Real.exp (η * ((v c - x) j - (v c - x) m))
  have hSpos : ∀ j c, 0 < S j c := fun j c ↦
    Finset.sum_pos (fun m _ ↦ mul_pos (q_pos _ _ _) (Real.exp_pos _)) Finset.univ_nonempty
  let R : Fin n → ℝ := fun c ↦ S j c * S h c
  have hRpos : ∀ c, 0 < R c := fun c ↦ mul_pos (hSpos j c) (hSpos h c)
  have hqR : ∀ c, q η (z + v c) j * q η (z + v c) h = q η z' j * q η z' h / R c := by
    intro c
    rw [hz, eq_div_iff (hRpos c).ne', mul_mul_mul_comm]
    exact congrArg₂ _ (q_add_mul η z' (v c - x) j) (q_add_mul η z' (v c - x) h)
  have hER : ∑ c, w c * R c ≤ Real.exp (18 * η ^ 2) := by
    calc ∑ c, w c * R c
        = ∑ m, ∑ u, q η z' m * q η z' u * ∑ c, w c *
            Real.exp (η * ((v c - x) j - (v c - x) m) + η * ((v c - x) h - (v c - x) u)) := by
          have e : ∀ c, w c * R c = ∑ m, ∑ u, q η z' m * q η z' u * (w c *
            Real.exp (η * ((v c - x) j - (v c - x) m) + η * ((v c - x) h - (v c - x) u))) := by
            intro c
            simp only [R, S]
            rw [Finset.sum_mul_sum]
            simp only [Finset.mul_sum, Real.exp_add]
            exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring
          rw [Finset.sum_congr rfl fun c _ ↦ e c, Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun u _ ↦ (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ m, ∑ u, q η z' m * q η z' u * Real.exp (18 * η ^ 2) := by
          refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun u _ ↦
            mul_le_mul_of_nonneg_left ?_ (mul_pos (q_pos _ _ _) (q_pos _ _ _)).le
          let g : Fin N → ℝ := fun l ↦ η * ((if l = j then 1 else 0) - (if l = m then 1 else 0) +
            (if l = h then 1 else 0) - if l = u then 1 else 0)
          have hgv : ∀ v : Fin N → ℝ, ∑ l, g l * v l = η * (v j - v m + v h - v u) := by
            intro v
            simp only [g, mul_assoc, ← Finset.mul_sum, sub_mul, add_mul, Finset.sum_sub_distrib,
              Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ite_true]
          have hh := avg_exp_le hw h1 hv hm g (-(6 * η)) (12 * η) (fun Y hY ↦ by
            rw [hgv]
            have h1 := hY j
            have h2 := hY m
            have h3 := hY h
            have h4 := hY u
            constructor <;>
              nlinarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2])
          have e : (12 * η) ^ 2 / 8 = 18 * η ^ 2 := by ring
          rw [e] at hh
          refine le_trans (le_of_eq (Finset.sum_congr rfl fun c _ ↦ ?_)) hh
          rw [hgv (fun l ↦ v c l - x l)]
          simp only [Pi.sub_apply]
          congr 2; ring
      _ = _ := by
          simp only [← Finset.sum_mul, ← Finset.mul_sum, sum_q, one_mul, mul_one]
  have hCS : 1 ≤ (∑ c, w c * R c) * ∑ c, w c / R c := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (Fin n))
      (r := w) (f := fun c ↦ w c * R c) (g := fun c ↦ w c / R c)
      (fun c _ ↦ mul_nonneg (hw c) (hRpos c).le)
      (fun c _ ↦ div_nonneg (hw c) (hRpos c).le)
      (fun c _ ↦ by have := (hRpos c).ne'; exact le_of_eq (by field_simp))
    rwa [h1, one_pow] at h
  have hS : 0 ≤ ∑ c, w c / R c :=
    Finset.sum_nonneg fun c _ ↦ div_nonneg (hw c) (hRpos c).le
  have h2 : Real.exp (-(18 * η ^ 2)) ≤ ∑ c, w c / R c := by
    have h2 := hCS.trans (mul_le_mul_of_nonneg_right hER hS)
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [mul_comm (Real.exp (18 * η ^ 2)) (∑ c, w c / R c)]
  calc _ ≤ (∑ c, w c / R c) * (q η z' j * q η z' h) :=
        mul_le_mul_of_nonneg_right h2 (mul_pos (q_pos _ _ _) (q_pos _ _ _)).le
    _ = _ := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hqR]; ring

theorem IsAvg.act_pr_le {B : Op N} {x : Fin N → ℝ} (hB : IsAvg B x) (hη : 0 ≤ η)
    (s : Finset (Fin N × Fin N)) (z : Fin N → ℝ) :
    act B (pr η s) z ≤ Real.exp (18 * η ^ 2) * pr η s (z + x) := by
  rw [act_pr, pr, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ ↦ hB.pair_le hη p.1 p.2 z

theorem IsAvg.le_act_pr {B : Op N} {x : Fin N → ℝ} (hB : IsAvg B x) (hη : 0 ≤ η)
    (s : Finset (Fin N × Fin N)) (z : Fin N → ℝ) :
    Real.exp (-(18 * η ^ 2)) * pr η s (z + x) ≤ act B (pr η s) z := by
  rw [act_pr, pr, Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ ↦ hB.le_pair hη p.1 p.2 z

/-- Larger losses change the pair sums by a bounded factor. -/
theorem pr_add_le (hη : 0 ≤ η) (s : Finset (Fin N × Fin N)) (z v : Fin N → ℝ)
    (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 3) : pr η s (z + v) ≤ Real.exp (6 * η) * pr η s z := by
  have h : ∀ j, q η (z + v) j ≤ Real.exp (3 * η) * q η z j := by
    intro j
    refine (q_add_le η z v j).trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (q_pos _ _ _).le
    have h1 := sum_q_mul_mem (η := η) z v hv
    nlinarith [h1.2, (hv j).1]
  rw [pr, pr, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  refine (mul_le_mul (h p.1) (h p.2) (q_pos _ _ _).le
    (mul_pos (Real.exp_pos _) (q_pos _ _ _)).le).trans (le_of_eq ?_)
  rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring

theorem le_pr_add (hη : 0 ≤ η) (s : Finset (Fin N × Fin N)) (z v : Fin N → ℝ)
    (hv : ∀ j, v j ∈ Set.Icc (0 : ℝ) 1) : pr η s z ≤ Real.exp (2 * η) * pr η s (z + v) := by
  have h : ∀ j, q η z j ≤ Real.exp η * q η (z + v) j := by
    intro j
    rw [← q_add_mul η z v j, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (q_pos _ _ _).le
    calc ∑ m, q η z m * Real.exp (η * (v j - v m)) ≤ ∑ m, q η z m * Real.exp η :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.2 (by nlinarith [(hv j).2, (hv m).1])) (q_pos _ _ _).le
      _ = _ := by rw [← Finset.sum_mul, sum_q, one_mul]
  rw [pr, pr, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  refine (mul_le_mul (h p.1) (h p.2) (q_pos _ _ _).le
    (mul_pos (Real.exp_pos _) (q_pos _ _ _)).le).trans (le_of_eq ?_)
  rw [mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring

end

end HonestForecasters
