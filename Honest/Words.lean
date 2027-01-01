module

public import Honest.Derivative

/-!
# Iterated coordinate derivatives

Taylor's formula with one term for every word in the coordinates.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

open scoped ContDiff

variable {N : ℕ} {f : (Fin N → ℝ) → ℝ}

theorem contDiff_D (hf : ContDiff ℝ ∞ f) (v : Fin N → ℝ) : ContDiff ℝ ∞ (D v f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem D_comm (hf : ContDiff ℝ ∞ f) (u v : Fin N → ℝ) : D u (D v f) = D v (D u f) := by
  funext z
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) z :=
    ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) z
  have h2 : ∀ u v : Fin N → ℝ, D u (D v f) z = fderiv ℝ (fderiv ℝ f) z u v := by
    intro u v
    change fderiv ℝ (fun y ↦ fderiv ℝ f y v) z u = _
    rw [fderiv_clm_apply h1 (differentiableAt_const v)]
    simp
  rw [h2, h2]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) u v

/-- The iterated derivative along a word in the coordinates. -/
def Dw : List (Fin N) → ((Fin N → ℝ) → ℝ) → (Fin N → ℝ) → ℝ
  | [], f => f
  | h :: w, f => D (bv h 1) (Dw w f)

theorem contDiff_Dw (hf : ContDiff ℝ ∞ f) (w : List (Fin N)) : ContDiff ℝ ∞ (Dw w f) := by
  induction w with
  | nil => exact hf
  | cons h w ih => exact contDiff_D ih _

theorem Dw_D (hf : ContDiff ℝ ∞ f) (w : List (Fin N)) (h : Fin N) :
    Dw w (D (bv h 1) f) = Dw (h :: w) f := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change D _ (Dw w _) = D _ (D _ (Dw w f))
    rw [ih, D_comm (contDiff_Dw hf w)]; rfl

/-- The order of the derivatives does not matter. -/
theorem Dw_erase (hf : ContDiff ℝ ∞ f) {w : List (Fin N)} {h : Fin N} (hw : h ∈ w) :
    Dw w f = Dw (w.erase h) (D (bv h 1) f) := by
  rw [Dw_D hf]
  induction w with
  | nil => simp at hw
  | cons b w ih =>
    by_cases hb : b = h
    · subst hb; simp
    · have hw' : h ∈ w := (List.mem_cons.1 hw).resolve_left fun h' ↦ hb h'.symm
      rw [List.erase_cons_tail (by simpa using hb)]
      change D _ (Dw w f) = D _ (D _ (Dw (w.erase h) f))
      rw [ih hw', D_comm (contDiff_Dw hf _)]; rfl

theorem Dw_act (R : Op N) (hf : ContDiff ℝ ∞ f) (w : List (Fin N)) :
    Dw w (act R f) = act R (Dw w f) := by
  induction w with
  | nil => rfl
  | cons h w ih =>
    change D _ (Dw w _) = act R (D _ (Dw w f))
    rw [ih, D_act _ ((contDiff_Dw hf w).differentiable (by simp))]

theorem contDiff_act (R : Op N) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (act R f) := by
  induction R using op_induction with
  | h0 => simp only [map_zero, LinearMap.zero_apply]; exact contDiff_const
  | hadd R S hR hS => rw [map_add, LinearMap.add_apply]; exact hR.add hS
  | hs u c =>
    have : act (sh u c) f = fun z ↦ c * f (z + u) := funext fun z ↦ act_sh u c f z
    rw [this]
    exact contDiff_const.mul (hf.comp (contDiff_id.add contDiff_const))

theorem hasDerivAt_line (hf : Differentiable ℝ f) (c t : Fin N → ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (c + s • t)) (D t f (c + s • t)) s := by
  have h1 : HasDerivAt (fun s : ℝ ↦ c + s • t) t s := by
    simpa using ((hasDerivAt_id s).smul_const t).const_add c
  exact (hf _).hasFDerivAt.comp_hasDerivAt s h1

/-- The derivative of order `m` along `t`, as a sum over the words of length `m`. -/
def Dt (m : ℕ) (t : Fin N → ℝ) (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) : ℝ :=
  ∑ w : Fin m → Fin N, (∏ a, t (w a)) * Dw (List.ofFn w) f z

theorem sum_words_succ {α β : Type*} [Fintype α] [AddCommMonoid β] (m : ℕ)
    (F : (Fin (m + 1) → α) → β) : ∑ w, F w = ∑ h, ∑ w : Fin m → α, F (Fin.cons h w) := by
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) ↦ α).sum_comp, Fintype.sum_prod_type]
  rfl

theorem hasDerivAt_Dt (hf : ContDiff ℝ ∞ f) (m : ℕ) (c t : Fin N → ℝ) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Dt m t f (c + s • t)) (Dt (m + 1) t f (c + s • t)) s := by
  have h : HasDerivAt (fun s : ℝ ↦ Dt m t f (c + s • t))
      (∑ w : Fin m → Fin N, (∏ a, t (w a)) * D t (Dw (List.ofFn w) f) (c + s • t)) s :=
    HasDerivAt.fun_sum fun w _ ↦
      (hasDerivAt_line ((contDiff_Dw hf _).differentiable (by simp)) c t s).const_mul _
  convert h using 1
  rw [Dt, sum_words_succ, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [D_eq_sum t, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Fin.prod_univ_succ, List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  change _ * D (bv h 1) (Dw (List.ofFn w) f) _ = _
  ring

theorem Dt_zero (t : Fin N → ℝ) (z : Fin N → ℝ) : Dt 0 t f z = f z := by simp [Dt, Dw]

/-- Taylor's formula. -/
theorem taylor_words (hf : ContDiff ℝ ∞ f) (M : ℕ) (c t : Fin N → ℝ) {K : ℝ}
    (hK : ∀ s ∈ Set.Icc (0 : ℝ) 1, |Dt M t f (c + s • t)| ≤ K) :
    |f (c + t) - ∑ m ∈ Finset.range M, Dt m t f c / m.factorial| ≤ K / M.factorial := by
  have key : ∀ M l, (∀ s ∈ Set.Icc (0 : ℝ) 1, |Dt (l + M) t f (c + s • t)| ≤ K) →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, |Dt l t f (c + s • t) -
        ∑ m ∈ Finset.range M, Dt (l + m) t f c * (s ^ m / m.factorial)| ≤
          K * (s ^ M / M.factorial) := by
    intro M
    induction M with
    | zero => intro l h s hs; simpa using h s hs
    | succ M ih =>
      intro l h
      have h1 := ih (l + 1) (by rwa [show l + 1 + M = l + (M + 1) by ring])
      have hpow : ∀ (m : ℕ) (s : ℝ), HasDerivAt (fun s : ℝ ↦ s ^ (m + 1) / (m + 1).factorial)
          (s ^ m / m.factorial) s := by
        intro m s
        convert (hasDerivAt_pow (m + 1) s).div_const ((m + 1).factorial : ℝ) using 1
        rw [Nat.factorial_succ, Nat.add_sub_cancel]
        push_cast
        field_simp
      let ψ : ℝ → ℝ := fun s ↦ Dt l t f (c + s • t) -
        ∑ m ∈ Finset.range (M + 1), Dt (l + m) t f c * (s ^ m / m.factorial)
      have hd : ∀ s, HasDerivAt ψ (Dt (l + 1) t f (c + s • t) -
          ∑ m ∈ Finset.range M, Dt (l + 1 + m) t f c * (s ^ m / m.factorial)) s := by
        intro s
        refine (hasDerivAt_Dt hf l c t s).sub ?_
        simp only [Finset.sum_range_succ', pow_zero]
        refine HasDerivAt.add_const _ (HasDerivAt.fun_sum fun m _ ↦ ?_)
        rw [show l + 1 + m = l + (m + 1) by ring]
        exact (hpow m s).const_mul _
      have h0 : ψ 0 = 0 := by
        simp only [ψ]
        rw [Finset.sum_range_succ', Finset.sum_eq_zero fun m _ ↦ by simp]
        simp
      exact image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := ψ)
        (B := fun s ↦ K * (s ^ (M + 1) / (M + 1).factorial))
        (fun s _ ↦ (hd s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hd s).hasDerivWithinAt) (by rw [h0]; simp)
        (fun s ↦ (hpow M s).const_mul K) fun s hs ↦ h1 s ⟨hs.1, hs.2.le⟩
  have h := key M 0 (by simpa using hK) 1 (by simp)
  simpa [Dt_zero, div_eq_mul_inv] using h

/-- The bound for the derivatives along `t`. -/
theorem abs_Dt_le {m : ℕ} {t z : Fin N → ℝ} {τ B : ℝ} (ht : ∀ h, |t h| ≤ τ)
    (hB : ∀ w : Fin m → Fin N, |Dw (List.ofFn w) f z| ≤ B) : |Dt m t f z| ≤ (N * τ) ^ m * B := by
  have h1 : ∀ w : Fin m → Fin N, |(∏ a, t (w a)) * Dw (List.ofFn w) f z| ≤ τ ^ m * B := by
    intro w
    rw [abs_mul, Finset.abs_prod]
    have h2 : ∏ a, |t (w a)| ≤ τ ^ m := by
      simpa using Finset.prod_le_prod₀ (s := Finset.univ) (fun a _ ↦ abs_nonneg (t (w a)))
        fun a _ ↦ ht (w a)
    exact mul_le_mul h2 (hB w) (abs_nonneg _) ((Finset.prod_nonneg fun _ _ ↦ abs_nonneg _).trans h2)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun w _ ↦ h1 w).trans ?_)
  simp [mul_pow, mul_assoc]

end HonestForecasters
