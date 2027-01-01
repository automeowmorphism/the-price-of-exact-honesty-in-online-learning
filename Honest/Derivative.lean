module

public import Honest.Average

/-!
# Iterated derivatives of the weights

A difference between an average of translations and its linear part costs two derivatives.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N : ℕ}

/-- The directional derivative. -/
def D (v : Fin N → ℝ) (g : (Fin N → ℝ) → ℝ) : (Fin N → ℝ) → ℝ := fun z ↦ fderiv ℝ g z v

/-- The iterated derivatives of `g` of order `l ≤ d`, in directions with entries in `[-1, 1]`, are
at most `c l * F`. -/
def Good : ℕ → (ℕ → ℝ) → ((Fin N → ℝ) → ℝ) → ((Fin N → ℝ) → ℝ) → Prop
  | 0, c, F, g => ∀ z, |g z| ≤ c 0 * F z
  | d + 1, c, F, g => (∀ z, |g z| ≤ c 0 * F z) ∧ Differentiable ℝ g ∧
      ∀ v : Fin N → ℝ, (∀ j, |v j| ≤ 1) → Good d (fun l ↦ c (l + 1)) F (D v g)

variable {d : ℕ} {c c' : ℕ → ℝ} {F G g h : (Fin N → ℝ) → ℝ}

theorem Good.val (H : Good d c F g) (z : Fin N → ℝ) : |g z| ≤ c 0 * F z := by
  cases d with
  | zero => exact H z
  | succ d => exact H.1 z

theorem Good.pred (H : Good (d + 1) c F g) : Good d c F g := by
  induction d generalizing c g with
  | zero => exact H.1
  | succ d ih => exact ⟨H.1, H.2.1, fun v hv ↦ ih (H.2.2 v hv)⟩

theorem Good.of_le {e : ℕ} (H : Good d c F g) (he : e ≤ d) : Good e c F g := by
  induction d, he using Nat.le_induction with
  | base => exact H
  | succ d _ ih => exact ih H.pred

theorem Good.mono (H : Good d c F g) (hF : ∀ z, 0 ≤ F z) (h : ∀ l, c l ≤ c' l) :
    Good d c' F g := by
  induction d generalizing c c' g with
  | zero => exact fun z ↦ (H z).trans (mul_le_mul_of_nonneg_right (h 0) (hF z))
  | succ d ih =>
    exact ⟨fun z ↦ (H.1 z).trans (mul_le_mul_of_nonneg_right (h 0) (hF z)), H.2.1,
      fun v hv ↦ ih (H.2.2 v hv) fun l ↦ h (l + 1)⟩

theorem Good.sum {ι : Type*} (s : Finset ι) (a : ι → ℝ) (F g : ι → (Fin N → ℝ) → ℝ)
    (ha : ∀ i ∈ s, |a i| ≤ 1) (H : ∀ i ∈ s, Good d c (F i) (g i)) :
    Good d c (fun z ↦ ∑ i ∈ s, F i z) (fun z ↦ ∑ i ∈ s, a i * g i z) := by
  have hv : ∀ (c : ℕ → ℝ) (g : ι → (Fin N → ℝ) → ℝ),
      (∀ i ∈ s, ∀ z, |g i z| ≤ c 0 * F i z) → ∀ z,
      |∑ i ∈ s, a i * g i z| ≤ c 0 * ∑ i ∈ s, F i z := by
    intro c g h z
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ha i hi)).trans (h i hi z)
  induction d generalizing c g with
  | zero => exact hv c g H
  | succ d ih =>
    refine ⟨hv c g fun i hi ↦ (H i hi).1, ?_, fun v hvv ↦ ?_⟩
    · exact Differentiable.fun_sum fun i hi ↦ (H i hi).2.1.const_mul (a i)
    · have e : D v (fun z ↦ ∑ i ∈ s, a i * g i z) = fun z ↦ ∑ i ∈ s, a i * D v (g i) z := by
        funext z
        simp only [D]
        rw [fderiv_fun_sum fun i hi ↦ ((H i hi).2.1 z).const_mul (a i)]
        simp only [FunLike.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [fderiv_const_mul ((H i hi).2.1 z)]
        rfl
      rw [e]
      exact ih _ fun i hi ↦ (H i hi).2.2 v hvv

theorem Good.const_mul (H : Good d c F g) (a : ℝ) :
    Good d (fun l ↦ |a| * c l) F (fun z ↦ a * g z) := by
  induction d generalizing c g with
  | zero =>
    intro z
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (H z) (abs_nonneg _)
  | succ d ih =>
    refine ⟨fun z ↦ ?_, H.2.1.const_mul a, fun v hv ↦ ?_⟩
    · rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (H.1 z) (abs_nonneg _)
    · have e : D v (fun z ↦ a * g z) = fun z ↦ a * D v g z := by
        funext z
        simp only [D]
        rw [fderiv_const_mul (H.2.1 z)]
        rfl
      rw [e]
      exact ih (H.2.2 v hv)

theorem Good.add (H : Good d c F g) (H' : Good d c' F h) :
    Good d (fun l ↦ c l + c' l) F (fun z ↦ g z + h z) := by
  induction d generalizing c c' g h with
  | zero =>
    intro z
    rw [add_mul]
    exact (abs_add_le _ _).trans (add_le_add (H z) (H' z))
  | succ d ih =>
    refine ⟨fun z ↦ ?_, H.2.1.add H'.2.1, fun v hv ↦ ?_⟩
    · rw [add_mul]
      exact (abs_add_le _ _).trans (add_le_add (H.1 z) (H'.1 z))
    · have e : D v (fun z ↦ g z + h z) = fun z ↦ D v g z + D v h z := by
        funext z
        simp only [D]
        rw [fderiv_fun_add (H.2.1 z) (H'.2.1 z)]
        rfl
      rw [e]
      exact ih (H.2.2 v hv) (H'.2.2 v hv)

/-! ## The weights -/

section
variable [NeZero N] {η : ℝ}

theorem differentiable_q (j : Fin N) : Differentiable ℝ fun z : Fin N → ℝ ↦ q η z j := by
  unfold q
  have h1 : Differentiable ℝ fun z : Fin N → ℝ ↦ Real.exp (-η * z j) := by fun_prop
  have h2 : Differentiable ℝ fun z : Fin N → ℝ ↦ ∑ m, Real.exp (-η * z m) := by fun_prop
  simp only [div_eq_mul_inv]
  exact h1.mul (h2.inv fun z ↦ (sum_exp_pos η z).ne')

theorem differentiable_pot : Differentiable ℝ (pot η : (Fin N → ℝ) → ℝ) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold pot
  refine Differentiable.const_mul (Differentiable.log (by fun_prop) fun z ↦ ?_) _
  exact mul_ne_zero (by positivity) (sum_exp_pos η z).ne'

omit [NeZero N] in
theorem hasDerivAt_exp_line (z v : Fin N → ℝ) (j : Fin N) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-η * (z + t • v) j))
      (Real.exp (-η * z j) * (-η * v j)) 0 := by
  have h : HasDerivAt (fun t : ℝ ↦ -η * (z j + t * v j)) (-η * v j) 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).mul_const (v j)).const_add (z j)).const_mul (-η)
    simpa using this
  have := h.exp
  simpa using this

theorem D_q (v : Fin N → ℝ) (j : Fin N) (z : Fin N → ℝ) :
    D v (fun z ↦ q η z j) z = η * (∑ b, q η z b * v b - v j) * q η z j := by
  rw [D, ← (differentiable_q j z).lineDeriv_eq_fderiv, lineDeriv]
  have h1 := hasDerivAt_exp_line (η := η) z v j
  have h2 : HasDerivAt (fun t : ℝ ↦ ∑ m, Real.exp (-η * (z + t • v) m))
      (∑ m, Real.exp (-η * z m) * (-η * v m)) 0 :=
    HasDerivAt.fun_sum fun m _ ↦ hasDerivAt_exp_line z v m
  have hS := (sum_exp_pos η z).ne'
  have h3 := h1.div h2 (by simpa using hS)
  have h4 : (fun t : ℝ ↦ q η (z + t • v) j) =
      fun t : ℝ ↦ Real.exp (-η * (z + t • v) j) / ∑ m, Real.exp (-η * (z + t • v) m) := rfl
  rw [h4]
  refine h3.deriv.trans ?_
  have e : ∑ b, q η z b * v b = (∑ m, Real.exp (-η * z m) * v m) / ∑ m, Real.exp (-η * z m) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ ↦ by simp only [q]; ring
  have e2 : ∑ m, Real.exp (-η * z m) * (-η * v m) = -η * ∑ m, Real.exp (-η * z m) * v m := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [e, e2]
  simp only [zero_smul, add_zero, q]
  field_simp
  ring

theorem D_q_self (j : Fin N) :
    D (bv j 1) (fun z ↦ q η z j) = fun z ↦ -η * pr η ({j} ×ˢ Finset.univ.erase j) z := by
  funext z
  rw [D_q, pr, Finset.sum_product]
  simp only [Finset.sum_singleton]
  rw [← Finset.mul_sum]
  have h1 := Finset.add_sum_erase Finset.univ (fun m ↦ q η z m) (Finset.mem_univ j)
  rw [sum_q] at h1
  have h2 : ∑ b, q η z b * (bv j 1 : Fin N → ℝ) b = q η z j := by simp [Pi.single_apply]
  have h3 : (bv j 1 : Fin N → ℝ) j = 1 := Pi.single_eq_same j 1
  rw [h2, show ∑ m ∈ Finset.univ.erase j, q η z m = 1 - q η z j by linarith, h3]
  ring

theorem D_q_of_ne {i a : Fin N} (hia : i ≠ a) :
    D (bv a 1) (fun z ↦ q η z i) = fun z ↦ η * pr η {(i, a)} z := by
  funext z
  have h2 : ∑ b, q η z b * (bv a 1 : Fin N → ℝ) b = q η z a := by simp [Pi.single_apply]
  have h3 : (bv a 1 : Fin N → ℝ) i = 0 := Pi.single_eq_of_ne hia 1
  rw [D_q, h2, h3, pr, Finset.sum_singleton]
  ring

theorem D_pot (hη : 0 < η) (v z : Fin N → ℝ) : D v (pot η) z = ∑ b, v b * q η z b := by
  rw [D, ← (differentiable_pot z).lineDeriv_eq_fderiv, lineDeriv]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h2 : HasDerivAt (fun t : ℝ ↦ ∑ m, Real.exp (-η * (z + t • v) m))
      (∑ m, Real.exp (-η * z m) * (-η * v m)) 0 :=
    HasDerivAt.fun_sum fun m _ ↦ hasDerivAt_exp_line z v m
  have hS := (sum_exp_pos η z).ne'
  have h3 := ((h2.const_mul (1 / N : ℝ)).log (by
    simpa using And.intro (NeZero.ne N) (by simpa using hS))).const_mul (-(1 / η))
  have h4 : (fun t : ℝ ↦ pot η (z + t • v)) = fun t : ℝ ↦
    -(1 / η) * Real.log ((1 / N : ℝ) * ∑ m, Real.exp (-η * (z + t • v) m)) := rfl
  rw [h4]
  refine h3.deriv.trans ?_
  have e : ∑ b, v b * q η z b = (∑ m, Real.exp (-η * z m) * v m) / ∑ m, Real.exp (-η * z m) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun m _ ↦ by simp only [q]; ring
  have e2 : ∑ m, Real.exp (-η * z m) * (-η * v m) = -η * ∑ m, Real.exp (-η * z m) * v m := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
  rw [e, e2]
  simp only [zero_smul, add_zero]
  field_simp

/-- A product of weights. -/
def qL (η : ℝ) (J : List (Fin N)) (z : Fin N → ℝ) : ℝ := (J.map (q η z)).prod

omit [NeZero N] in
theorem qL_cons (b : Fin N) (J : List (Fin N)) (z : Fin N → ℝ) :
    qL η (b :: J) z = q η z b * qL η J z := by simp [qL]

theorem qL_nonneg (J : List (Fin N)) (z : Fin N → ℝ) : 0 ≤ qL η J z := by
  induction J with
  | nil => simp [qL]
  | cons b J ih => rw [qL_cons]; exact mul_nonneg (q_pos _ _ _).le ih

theorem differentiable_qL (J : List (Fin N)) : Differentiable ℝ (qL η J) := by
  induction J with
  | nil =>
    have : qL η ([] : List (Fin N)) = fun _ ↦ 1 := by funext z; simp [qL]
    rw [this]; exact differentiable_const 1
  | cons b J ih =>
    have : qL η (b :: J) = fun z ↦ q η z b * qL η J z := funext fun z ↦ qL_cons b J z
    rw [this]
    exact (differentiable_q b).mul ih

theorem D_qL (v : Fin N → ℝ) (J : List (Fin N)) (z : Fin N → ℝ) :
    D v (qL η J) z = η * (J.length * ∑ b, q η z b * v b - (J.map v).sum) * qL η J z := by
  induction J with
  | nil =>
    have : qL η ([] : List (Fin N)) = fun _ ↦ 1 := by funext z; simp [qL]
    simp [D, this]
  | cons b J ih =>
    have e : qL η (b :: J) = fun z ↦ q η z b * qL η J z := funext fun z ↦ qL_cons b J z
    have h1 := D_q (η := η) v b z
    simp only [D] at ih h1 ⊢
    rw [e, fderiv_fun_mul (differentiable_q b z) (differentiable_qL J z)]
    change q η z b * fderiv ℝ (qL η J) z v + qL η J z * fderiv ℝ (fun z ↦ q η z b) z v = _
    rw [ih, h1]
    simp only [List.length_cons, List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- The bound on the derivatives of a product of `r` weights. -/
def cf (η : ℝ) (r l : ℕ) : ℝ := (2 * η) ^ l * ∏ i ∈ Finset.range l, ((r : ℝ) + i)

omit [NeZero N] in
theorem cf_nonneg (hη : 0 ≤ η) (r l : ℕ) : 0 ≤ cf η r l :=
  mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦ by positivity)

omit [NeZero N] in
theorem cf_succ (r l : ℕ) : cf η r (l + 1) = 2 * η * r * cf η (r + 1) l := by
  simp only [cf, Finset.prod_range_succ', Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
  rw [Finset.prod_congr rfl fun (i : ℕ) _ ↦ show (r : ℝ) + ((i : ℝ) + 1) = r + 1 + i by ring]
  ring

omit [NeZero N] in
theorem cf_le (hη : 0 ≤ η) (r l : ℕ) : cf η r l ≤ cf η (r + 1) l := by
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ ?_)
    (by positivity)
  push_cast; linarith

theorem good_qL (hη : 0 ≤ η) (d : ℕ) (J : List (Fin N)) :
    Good d (cf η J.length) (qL η J) (qL η J) := by
  have hv : ∀ J : List (Fin N), ∀ z, |qL η J z| ≤ cf η J.length 0 * qL η J z := fun J z ↦ by
    simp [cf, abs_of_nonneg (qL_nonneg J z)]
  induction d generalizing J with
  | zero => exact hv J
  | succ d ih =>
    refine ⟨hv J, differentiable_qL J, fun v hvv ↦ ?_⟩
    have h1 := (Good.sum (c := cf η (J.length + 1)) Finset.univ v
      (fun b ↦ qL η (b :: J)) (fun b ↦ qL η (b :: J))
      (fun b _ ↦ hvv b) fun b _ ↦ by exact ih (b :: J)).const_mul (η * J.length)
    have hF : (fun z ↦ ∑ b, qL η (b :: J) z) = qL η J := by
      funext z
      simp only [qL_cons, ← Finset.sum_mul, sum_q, one_mul]
    rw [hF] at h1
    have h2 := (ih J).const_mul (-(η * (J.map v).sum))
    have hs : |(J.map v).sum| ≤ J.length := by
      clear h1 h2 hF
      induction J with
      | nil => simp
      | cons b J ihJ =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have := abs_add_le (v b) (J.map v).sum
        linarith [hvv b]
    have e : D v (qL η J) = fun z ↦ η * J.length * ∑ b, v b * qL η (b :: J) z +
        -(η * (J.map v).sum) * qL η J z := by
      funext z
      rw [D_qL]
      simp only [qL_cons]
      have : ∑ b, v b * (q η z b * qL η J z) = (∑ b, q η z b * v b) * qL η J z := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun b _ ↦ by ring
      rw [this]; ring
    rw [e]
    refine (h1.add h2).mono (qL_nonneg J) fun l ↦ ?_
    rw [cf_succ, abs_neg, abs_mul, abs_mul, abs_of_nonneg hη, Nat.abs_cast]
    have h3 := cf_le hη J.length l
    have h4 := cf_nonneg hη J.length l
    have h5 : η * |(J.map v).sum| * cf η J.length l ≤ η * J.length * cf η (J.length + 1) l :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs hη) h3 h4 (by positivity)
    linarith

theorem good_pr (hη : 0 ≤ η) (d : ℕ) (s : Finset (Fin N × Fin N)) :
    Good d (cf η 2) (pr η s) (pr η s) := by
  have h := Good.sum (c := cf η 2) s (fun _ ↦ 1) (fun p ↦ qL η [p.1, p.2]) (fun p ↦ qL η [p.1, p.2])
    (fun _ _ ↦ by simp) (fun p _ ↦ good_qL hη d [p.1, p.2])
  have e : (fun z ↦ ∑ p ∈ s, qL η [p.1, p.2] z) = pr η s := by
    funext z; simp [qL, pr]
  have e' : (fun z ↦ ∑ p ∈ s, 1 * qL η [p.1, p.2] z) = pr η s := by
    funext z; simp [qL, pr]
  rw [e, e'] at h
  exact h

theorem good_D_pot (hη : 0 < η) (d : ℕ) (v : Fin N → ℝ) (hv : ∀ j, |v j| ≤ 1) :
    Good d (cf η 1) (fun _ ↦ 1) (D v (pot η)) := by
  have h := Good.sum (c := cf η 1) Finset.univ v (fun b ↦ qL η [b]) (fun b ↦ qL η [b])
    (fun b _ ↦ hv b) (fun b _ ↦ good_qL hη.le d [b])
  have e : (fun z : Fin N → ℝ ↦ ∑ b, qL η [b] z) = fun _ ↦ 1 := by
    funext z; simp [qL, sum_q]
  have e2 : D v (pot η) = fun z ↦ ∑ b, v b * qL η [b] z := by
    funext z; rw [D_pot hη]; simp [qL]
  rw [e] at h
  rw [e2]; exact h

end

/-! ## Operators and derivatives -/

theorem op_induction {P : Op N → Prop} (R : Op N) (h0 : P 0)
    (hadd : ∀ R S, P R → P S → P (R + S)) (hs : ∀ u c, P (sh u c)) : P R :=
  AddMonoidAlgebra.induction_linear R h0 hadd hs

theorem differentiable_act (R : Op N) (hg : Differentiable ℝ g) : Differentiable ℝ (act R g) := by
  induction R using op_induction with
  | h0 => simp only [map_zero, LinearMap.zero_apply]; exact differentiable_const 0
  | hadd R S hR hS => rw [map_add, LinearMap.add_apply]; exact hR.add hS
  | hs u c =>
    have : act (sh u c) g = fun z ↦ c * g (z + u) := funext fun z ↦ act_sh u c g z
    rw [this]
    exact (hg.comp (differentiable_id.add_const u)).const_mul c

theorem D_act (R : Op N) (hg : Differentiable ℝ g) (v : Fin N → ℝ) :
    D v (act R g) = act R (D v g) := by
  induction R using op_induction with
  | h0 =>
    funext z
    simp only [map_zero, LinearMap.zero_apply, D]
    have : (0 : (Fin N → ℝ) → ℝ) = fun _ ↦ 0 := rfl
    rw [this, fderiv_fun_const]; rfl
  | hadd R S hR hS =>
    rw [map_add, LinearMap.add_apply, LinearMap.add_apply, ← hR, ← hS]
    funext z
    simp only [D, Pi.add_apply]
    rw [fderiv_add (differentiable_act R hg z) (differentiable_act S hg z)]
    rfl
  | hs u c =>
    have : act (sh u c) g = fun z ↦ c * g (z + u) := funext fun z ↦ act_sh u c g z
    funext z
    have hd : DifferentiableAt ℝ (fun z ↦ g (z + u)) z :=
      (hg _).comp z (differentiableAt_id.add_const u)
    rw [this, act_sh, D, D, fderiv_const_mul hd, fderiv_comp_add_right]
    rfl

/-- The mean value theorem along a line. -/
theorem exists_line (hg : Differentiable ℝ g) (u z : Fin N → ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ t ∈ Set.Ioo 0 a, g (z + a • u) - g z = a * D u g (z + t • u) := by
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ ↦ g (z + t • u)) (D u g (z + t • u)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ ↦ z + t • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add z
    exact (hg _).hasFDerivAt.comp_hasDerivAt t h1
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ g (z + t • u))
    (fun t ↦ D u g (z + t • u)) ha
    (fun t _ ↦ (hd t).continuousAt.continuousWithinAt) fun t _ ↦ hd t
  refine ⟨t, ht, ?_⟩
  rw [h]
  simp only [zero_smul, add_zero, sub_zero]
  field_simp

/-- The linear part of the translation by `x`, with difference quotients of step `e`. -/
def Lop (e : ℝ) (x : Fin N → ℝ) : Op N := 1 + ∑ j, (x j / e) • (sh (bv j e) 1 - 1)

theorem act_one (g : (Fin N → ℝ) → ℝ) : act (1 : Op N) g = g := by
  rw [map_one]; rfl

theorem act_Lop (e : ℝ) (x z : Fin N → ℝ) (g : (Fin N → ℝ) → ℝ) :
    act (Lop e x) g z = g z + ∑ j, x j / e * (g (z + bv j e) - g z) := by
  rw [Lop, map_add, LinearMap.add_apply, Pi.add_apply, act_one, map_sum, LinearMap.sum_apply,
    Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, LinearMap.smul_apply, Pi.smul_apply, map_sub, LinearMap.sub_apply, Pi.sub_apply,
    act_sh, act_one, one_mul, smul_eq_mul]

/-- Second order Taylor bound. -/
theorem taylor {K : ℝ}
    (hK : ∀ z v, (∀ j, v j ∈ Set.Icc (0 : ℝ) 3) → F (z + v) ≤ K * F z)
    (hc : 0 ≤ c 1) (hg : Differentiable ℝ g) (u : Fin N → ℝ) (hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1)
    (H : Good 1 c F (D u g)) {a : ℝ} (ha : 0 < a) (ha3 : a ≤ 3) (z : Fin N → ℝ) :
    |g (z + a • u) - g z - a * D u g z| ≤ a ^ 2 * (K * c 1 * F z) := by
  obtain ⟨t, ht, h⟩ := exists_line hg u z ha
  obtain ⟨t', ht', h'⟩ := exists_line H.2.1 u z ht.1
  have h2 := (H.2.2 u fun j ↦ abs_le.2 ⟨by linarith [(hu j).1], (hu j).2⟩).val (z + t' • u)
  have h3 := hK z (t' • u) fun j ↦ by
    have := hu j
    simp only [Pi.smul_apply, smul_eq_mul]
    constructor
    · exact mul_nonneg ht'.1.le this.1
    · nlinarith [this.1, this.2, ht'.1, ht'.2, ht.2]
  rw [h, ← mul_sub, h', ← mul_assoc, abs_mul, abs_of_pos (mul_pos ha ht.1), sq]
  have h4 : |D u (D u g) (z + t' • u)| ≤ K * c 1 * F z := by
    refine h2.trans ?_
    simp only [zero_add]
    calc c 1 * F (z + t' • u) ≤ c 1 * (K * F z) := mul_le_mul_of_nonneg_left h3 hc
      _ = _ := by ring
  exact mul_le_mul (mul_le_mul_of_nonneg_left ht.2.le ha.le) h4 (abs_nonneg _) (by positivity)

theorem D_eq_sum (v : Fin N → ℝ) (g : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    D v g z = ∑ j, v j * D (bv j 1) g z := by
  have : v = ∑ j, v j • (bv j 1 : Fin N → ℝ) := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  simp only [D]
  conv_lhs => rw [this]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]

theorem D_smul (a : ℝ) (v : Fin N → ℝ) (g : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    D (a • v) g z = a * D v g z := by
  simp only [D, map_smul, smul_eq_mul]

theorem bv_mem (j i : Fin N) : (bv j 1 : Fin N → ℝ) i ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : i = j
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

section
variable [NeZero N] {B : Op N} {x : Fin N → ℝ}

/-- The difference of the linear part and the average has order two. -/
theorem mark_val (hB : IsAvg B x) (hF : ∀ z, 0 ≤ F z) {K : ℝ}
    (hK : ∀ z v, (∀ j, v j ∈ Set.Icc (0 : ℝ) 3) → F (z + v) ≤ K * F z)
    (hK0 : 0 ≤ K) (hc : 0 ≤ c 1) (hg : Differentiable ℝ g)
    (H : ∀ u : Fin N → ℝ, (∀ j, |u j| ≤ 1) → Good 1 c F (D u g)) (z : Fin N → ℝ) :
    |act (Lop (1 / N) x - B) g z| ≤ 12 * K * c 1 * F z := by
  obtain ⟨n, w, v, hw, h1, hv, hm, rfl⟩ := hB
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hu1 : ∀ u : Fin N → ℝ, (∀ j, u j ∈ Set.Icc (0 : ℝ) 1) → ∀ j, |u j| ≤ 1 := fun u hu j ↦
    abs_le.2 ⟨by linarith [(hu j).1], (hu j).2⟩
  set M := K * c 1 * F z with hM
  have hM0 : 0 ≤ M := mul_nonneg (mul_nonneg hK0 hc) (hF z)
  -- each difference quotient
  have hq : ∀ j, |g (z + bv j (1 / N : ℝ)) - g z - 1 / N * D (bv j 1) g z| ≤
      (1 / N : ℝ) ^ 2 * M := by
    intro j
    have := taylor hK hc hg (bv j 1) (bv_mem j) (H _ (hu1 _ (bv_mem j)))
      (a := 1 / N) (by positivity) (by rw [div_le_iff₀ hN0]; linarith) z
    have e : ((1 / N : ℝ) • (bv j 1 : Fin N → ℝ)) = bv j (1 / N) := by
      simp [← Pi.single_smul]
    rwa [e] at this
  -- each value of the translation
  have hc1 : ∀ i, |g z + ∑ j, v i j / (1 / N) * (g (z + bv j (1 / N : ℝ)) - g z) - g (z + v i)| ≤
      12 * M := by
    intro i
    let u : Fin N → ℝ := (1 / 3 : ℝ) • v i
    have hu : ∀ j, u j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ by
      have := hv i j
      simp only [u, Pi.smul_apply, smul_eq_mul]
      constructor <;> linarith [this.1, this.2]
    have h3 := taylor hK hc hg u hu (H _ (hu1 _ hu)) (a := 3) (by norm_num) le_rfl z
    have e : (3 : ℝ) • u = v i := by simp [u, smul_smul]
    rw [← D_smul, e] at h3
    have h4 : |∑ j, v i j / (1 / N) *
        (g (z + bv j (1 / N : ℝ)) - g z - 1 / N * D (bv j 1) g z)| ≤ 3 * M := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j, |v i j / (1 / N) * (g (z + bv j (1 / N : ℝ)) - g z - 1 / N * D (bv j 1) g z)|
          ≤ ∑ _j : Fin N, 3 * M / N := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have h0 : 0 ≤ v i j / (1 / N : ℝ) := div_nonneg (hv i j).1 (by positivity)
            rw [abs_mul, abs_of_nonneg h0]
            calc v i j / (1 / N : ℝ) * _ ≤ 3 / (1 / N : ℝ) * ((1 / N : ℝ) ^ 2 * M) :=
                  mul_le_mul (div_le_div_of_nonneg_right (hv i j).2 (by positivity)) (hq j)
                    (abs_nonneg _) (by positivity)
              _ = 3 * M / N := by field_simp
        _ = 3 * M := by simp; field_simp
    have h5 : ∑ j, v i j / (1 / N) *
        (g (z + bv j (1 / N : ℝ)) - g z - 1 / N * D (bv j 1) g z) =
        ∑ j, v i j / (1 / N) * (g (z + bv j (1 / N : ℝ)) - g z) - D (v i) g z := by
      rw [D_eq_sum (v i), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by field_simp
    rw [h5] at h4
    have e2 : g z + ∑ j, v i j / (1 / N) * (g (z + bv j (1 / N : ℝ)) - g z) - g (z + v i) =
        (∑ j, v i j / (1 / N) * (g (z + bv j (1 / N : ℝ)) - g z) - D (v i) g z) -
          (g (z + v i) - g z - D (v i) g z) := by ring
    rw [e2]
    refine (abs_sub _ _).trans ?_
    linarith
  have e3 : act (Lop (1 / N) x - ∑ i, sh (v i) (w i)) g z = ∑ i, w i *
      (g z + ∑ j, v i j / (1 / N) * (g (z + bv j (1 / N : ℝ)) - g z) - g (z + v i)) := by
    rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, act_sum_sh, act_Lop]
    simp only [mul_sub (w _), mul_add (w _), Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [← Finset.sum_mul, h1, one_mul]
    congr 2
    simp only [Finset.mul_sum (s := Finset.univ (α := Fin N))]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hm j, Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e3]
  calc |∑ i, w i * _| ≤ ∑ i, w i * (12 * M) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left (hc1 i) (hw i)
    _ = _ := by rw [← Finset.sum_mul, h1, hM]; ring

theorem mark_good (hB : IsAvg B x) (hF : ∀ z, 0 ≤ F z) {K : ℝ}
    (hK : ∀ z v, (∀ j, v j ∈ Set.Icc (0 : ℝ) 3) → F (z + v) ≤ K * F z)
    (hK0 : 0 ≤ K) (hc : ∀ l, 0 ≤ c l) (hg : Differentiable ℝ g)
    (H : ∀ u : Fin N → ℝ, (∀ j, |u j| ≤ 1) → Good (d + 1) c F (D u g)) :
    Good d (fun l ↦ 12 * K * c (l + 1)) F (act (Lop (1 / N) x - B) g) := by
  induction d generalizing c g with
  | zero => exact mark_val hB hF hK hK0 (hc 1) hg H
  | succ d ih =>
    refine ⟨mark_val hB hF hK hK0 (hc 1) hg fun u hu ↦ (H u hu).of_le (by omega),
      differentiable_act _ hg, fun v hv ↦ ?_⟩
    rw [D_act _ hg]
    exact ih (fun l ↦ hc (l + 1)) (H v hv).2.1 (H v hv).2.2

/-- Several marks. -/
theorem marks_good {ι : Type*} (S : Finset ι) (B : ι → Op N) (x : ι → Fin N → ℝ)
    (hB : ∀ s ∈ S, IsAvg (B s) (x s)) (hF : ∀ z, 0 ≤ F z) {K : ℝ}
    (hK : ∀ z v, (∀ j, v j ∈ Set.Icc (0 : ℝ) 3) → F (z + v) ≤ K * F z)
    (hK0 : 0 ≤ K) (hc : ∀ l, 0 ≤ c l) (H : Good (d + 2 * S.card) c F g) :
    Good d (fun l ↦ (12 * K) ^ S.card * c (l + 2 * S.card)) F
      (act (∏ s ∈ S, (Lop (1 / N) (x s) - B s)) g) := by
  classical
  induction S using Finset.induction_on generalizing d with
  | empty => simpa [act_one] using H
  | insert s S hs ih =>
    rw [Finset.prod_insert hs, act_mul, Finset.card_insert_of_notMem hs]
    rw [Finset.card_insert_of_notMem hs] at H
    have h1 := ih (d := d + 2) (fun u hu ↦ hB u (Finset.mem_insert_of_mem hu))
      (by rwa [show d + 2 + 2 * S.card = d + 2 * (S.card + 1) by ring])
    have h2 := mark_good (hB s (Finset.mem_insert_self _ _)) hF hK hK0
      (fun l ↦ mul_nonneg (by positivity) (hc _)) h1.2.1 h1.2.2
    refine h2.mono hF fun l ↦ le_of_eq ?_
    rw [pow_succ, show l + 1 + 1 + 2 * S.card = l + 2 * (S.card + 1) by ring]
    ring

end

end HonestForecasters
