module

public import Honest.Hard
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The skills of the experts

A skill is `ka N v` for a uniform `v`: a truncated exponential variable with rate `log N`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped unitInterval

namespace HonestForecasters

variable {N : ℕ}

/-- The skill at the quantile `v`. -/
def ka (N : ℕ) (v : ℝ) : ℝ := -Real.log (1 - (1 - 1 / N) * v) / Real.log N

/-- The mean skill. -/
def mean (N : ℕ) : ℝ := 1 / Real.log N - 1 / (N - 1)

theorem inv_le_half (hN : 2 ≤ N) : 0 < 1 / (N : ℝ) ∧ 1 / (N : ℝ) ≤ 1 / 2 := by
  have h : (2 : ℝ) ≤ N := by exact_mod_cast hN
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) h⟩

theorem log_pos' (hN : 2 ≤ N) : 0 < Real.log N :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < N))

theorem arg_ge (hN : 2 ≤ N) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    1 / (N : ℝ) ≤ 1 - (1 - 1 / N) * v ∧ (1 - 1 / (N : ℝ)) * (1 - v) ≤ 1 - (1 - 1 / N) * v ∧
      1 - (1 - 1 / N) * v ≤ 1 := by
  obtain ⟨h1, h2⟩ := inv_le_half hN
  obtain ⟨h3, h4⟩ := hv
  refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

theorem arg_pos (hN : 2 ≤ N) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : 0 < 1 - (1 - 1 / (N : ℝ)) * v :=
  (inv_le_half hN).1.trans_le (arg_ge hN hv).1

theorem ka_mem (hN : 2 ≤ N) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : ka N v ∈ Icc (0 : ℝ) 1 := by
  have h1 := arg_ge hN hv
  have h2 := arg_pos hN hv
  have hL := log_pos' hN
  constructor
  · exact div_nonneg (by linarith [Real.log_nonpos h2.le h1.2.2]) hL.le
  · rw [ka, div_le_one hL]
    have := Real.log_le_log (inv_le_half hN).1 h1.1
    rw [one_div, Real.log_inv, ← one_div] at this
    linarith

theorem hasDerivAt_arg (v : ℝ) :
    HasDerivAt (fun v : ℝ ↦ 1 - (1 - 1 / (N : ℝ)) * v) (-(1 - 1 / (N : ℝ))) v := by
  simpa using ((hasDerivAt_id v).const_mul (1 - 1 / (N : ℝ))).const_sub 1

theorem hasDerivAt_ka (hN : 2 ≤ N) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (ka N) ((1 - 1 / (N : ℝ)) / (1 - (1 - 1 / N) * v) / Real.log N) v := by
  have h := ((hasDerivAt_arg (N := N) v).log (arg_pos hN hv).ne').neg.div_const (Real.log N)
  exact h.congr_deriv (by rw [neg_div (1 - (1 - 1 / (N : ℝ)) * v), neg_neg])

/-- An antiderivative of the skill. -/
def anti (N : ℕ) (v : ℝ) : ℝ :=
  ((1 - (1 - 1 / N) * v) * Real.log (1 - (1 - 1 / N) * v) + (1 - 1 / N) * v) /
    ((1 - 1 / N) * Real.log N)

theorem hasDerivAt_anti (hN : 2 ≤ N) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (anti N) (ka N v) v := by
  have h0 := arg_pos hN hv
  have ha : (1 - 1 / (N : ℝ)) ≠ 0 := by linarith [(inv_le_half hN).2]
  have hL := (log_pos' hN).ne'
  have h1 := hasDerivAt_arg (N := N) v
  have h2 := ((h1.mul (h1.log h0.ne')).add
    ((hasDerivAt_id v).const_mul (1 - 1 / (N : ℝ)))).div_const ((1 - 1 / (N : ℝ)) * Real.log N)
  refine h2.congr_deriv ?_
  unfold ka
  generalize 1 - 1 / (N : ℝ) = a at *
  field_simp
  ring

theorem anti_zero : anti N 0 = 0 := by simp [anti]

theorem anti_one (hN : 2 ≤ N) : anti N 1 = mean N := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL := (log_pos' hN).ne'
  have h3 : (N : ℝ) - 1 ≠ 0 := by linarith
  have h4 : (N : ℝ) ≠ 0 := by linarith
  rw [anti, mean, show 1 - (1 - 1 / (N : ℝ)) * 1 = (N : ℝ)⁻¹ by ring, Real.log_inv,
    show 1 - 1 / (N : ℝ) = (N - 1) / N by field_simp]
  field_simp
  ring

theorem mean_mem (hN : 2 ≤ N) : mean N ∈ Icc (0 : ℝ) 1 := by
  have h0 : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (anti N) (ka N x) (Icc 0 1) x :=
    fun x hx ↦ (hasDerivAt_anti hN hx).hasDerivWithinAt
  have hc : ContinuousOn (anti N) (Icc 0 1) := fun x hx ↦ (h0 x hx).continuousWithinAt
  obtain ⟨x, hx, h⟩ := exists_hasDerivAt_eq_slope (anti N) (ka N) zero_lt_one hc
    fun x hx ↦ hasDerivAt_anti hN (Ioo_subset_Icc_self hx)
  rw [anti_zero, anti_one hN, sub_zero, sub_zero, div_one] at h
  rw [← h]
  exact ka_mem hN (Ioo_subset_Icc_self hx)

/-- The integral of `ka N - mean N` from `v` to one. -/
def tail (N : ℕ) (v : ℝ) : ℝ := mean N * v - anti N v

theorem hasDerivAt_tail (hN : 2 ≤ N) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (tail N) (mean N - ka N v) v := by
  have h := ((hasDerivAt_id v).const_mul (mean N)).sub (hasDerivAt_anti hN hv)
  rw [mul_one] at h
  exact h

theorem abs_tail_le (hN : 2 ≤ N) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : |tail N v| ≤ 1 - v := by
  have h := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := tail N) (C := 1) (fun x hx ↦ (hasDerivAt_tail hN hx).hasDerivWithinAt)
    (fun x hx ↦ by
      have h1 := ka_mem hN hx
      have h2 := mean_mem hN
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]) (right_mem_Icc.2 zero_le_one) hv
  have h1 : tail N 1 = 0 := by rw [tail, anti_one hN]; ring
  rwa [h1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_sub_comm v 1,
    abs_of_nonneg (by linarith [hv.2] : 0 ≤ 1 - v)] at h

/-- The weight in the integration by parts. -/
def wt (N : ℕ) (v : ℝ) : ℝ := tail N v * ((1 - 1 / (N : ℝ)) / (1 - (1 - 1 / N) * v) / Real.log N)

theorem abs_wt_le (hN : 2 ≤ N) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) : |wt N v| ≤ 1 / Real.log N := by
  have h1 := arg_ge hN hv
  have h2 := arg_pos hN hv
  have ha : (0 : ℝ) ≤ 1 - 1 / N := by linarith [(inv_le_half hN).2]
  have hL := log_pos' hN
  rw [wt, abs_mul, abs_of_nonneg (div_nonneg (div_nonneg ha h2.le) hL.le), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hL.le
  rw [← mul_div_assoc, div_le_one h2]
  refine (mul_le_mul_of_nonneg_right (abs_tail_le hN hv) ha).trans ?_
  rw [mul_comm]; exact h1.2.1

theorem continuousOn_ka (hN : 2 ≤ N) : ContinuousOn (ka N) (Icc 0 1) :=
  fun _ hv ↦ (hasDerivAt_ka hN hv).continuousAt.continuousWithinAt

theorem continuousOn_dka (hN : 2 ≤ N) :
    ContinuousOn (fun v ↦ (1 - 1 / (N : ℝ)) / (1 - (1 - 1 / N) * v) / Real.log N) (Icc 0 1) :=
  (continuousOn_const.div (by fun_prop) fun _ hv ↦ (arg_pos hN hv).ne').div_const _

theorem continuousOn_wt (hN : 2 ≤ N) : ContinuousOn (wt N) (Icc 0 1) :=
  ContinuousOn.mul (fun _ hv ↦ (hasDerivAt_tail hN hv).continuousAt.continuousWithinAt)
    (continuousOn_dka hN)

theorem continuous_ka (hN : 2 ≤ N) : Continuous fun v : I ↦ ka N v :=
  continuousOn_iff_continuous_domRestrict.1 (continuousOn_ka hN)

theorem continuous_wt (hN : 2 ≤ N) : Continuous fun v : I ↦ wt N v :=
  continuousOn_iff_continuous_domRestrict.1 (continuousOn_wt hN)

theorem integral_I (f : ℝ → ℝ) : ∫ v : I, f v = ∫ v in (0 : ℝ)..1, f v := by
  rw [unitInterval.measurePreserving_subtypeVal.integral_comp
    unitInterval.measurableEmbedding_subtypeVal f, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

/-- Integration by parts turns the covariance with a skill into the average of a derivative. -/
theorem stein (hN : 2 ≤ N) {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f')
    (e d : ℝ) :
    ∫ v : I, (ka N v - mean N) * f (e + d * ka N v) =
      d * ∫ v : I, wt N v * f' (e + d * ka N v) := by
  rw [integral_I fun v ↦ (ka N v - mean N) * f (e + d * ka N v),
    integral_I fun v ↦ wt N v * f' (e + d * ka N v)]
  have hI : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hk := continuousOn_ka hN
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := 1)
    (u := fun v ↦ f (e + d * ka N v)) (v := tail N)
    (u' := fun v ↦ f' (e + d * ka N v) *
      (d * ((1 - 1 / (N : ℝ)) / (1 - (1 - 1 / N) * v) / Real.log N)))
    (v' := fun v ↦ mean N - ka N v)
    (fun v hv ↦ by
      rw [hI] at hv
      exact (hf _).comp v (((hasDerivAt_ka hN hv).const_mul d).const_add e))
    (fun v hv ↦ hasDerivAt_tail hN (hI ▸ hv))
    (ContinuousOn.intervalIntegrable (by
      rw [hI]
      exact (hf'.comp_continuousOn (continuousOn_const.add (continuousOn_const.mul hk))).mul
        (continuousOn_const.mul (continuousOn_dka hN))))
    (ContinuousOn.intervalIntegrable (by rw [hI]; exact continuousOn_const.sub hk))
  have h1 : tail N 1 = 0 := by rw [tail, anti_one hN]; ring
  have h0 : tail N 0 = 0 := by rw [tail, anti_zero]; ring
  rw [h1, h0, mul_zero, mul_zero, sub_zero, zero_sub] at h
  rw [← intervalIntegral.integral_const_mul]
  have h2 : ∫ v in (0 : ℝ)..1, (ka N v - mean N) * f (e + d * ka N v) =
      -∫ v in (0 : ℝ)..1, f (e + d * ka N v) * (mean N - ka N v) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun v _ ↦ by ring
  rw [h2, h, neg_neg]
  exact intervalIntegral.integral_congr fun v _ ↦ by simp only [wt]; ring

/-! ## The best expert -/

theorem numeric (hN : 2 ≤ N) : 1 + Real.log N / 12 ≤
    Real.log ((N + 1) / 2) + Real.log N / (N - 1) := by
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have l3 : 1.09 ≤ Real.log 3 := by
    have h : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h' : Real.log ((9 : ℝ) / 8) = 2 * Real.log 3 - 3 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
        show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow, Real.log_pow]; norm_num
    have h'' := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 9 / 8 by norm_num)
    norm_num at h''
    linarith
  rcases (by omega : N = 2 ∨ N = 3 ∨ N = 4 ∨ (5 ≤ N ∧ N ≤ 13) ∨ 8 ≤ N) with
    rfl | rfl | rfl | ⟨h5, h13⟩ | h8
  · have h : Real.log ((2 + 1) / 2) = Real.log 3 - Real.log 2 := by
      rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
    push_cast
    rw [h]; norm_num; linarith
  · push_cast
    rw [show ((3 : ℝ) + 1) / 2 = 2 by norm_num]; norm_num; linarith
  · have h : Real.log 2 ≤ Real.log ((4 + 1) / 2) := Real.log_le_log (by norm_num) (by norm_num)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    push_cast
    rw [h4]; norm_num at h ⊢; linarith
  · have h5' : (5 : ℝ) ≤ N := by exact_mod_cast h5
    have h13' : (N : ℝ) ≤ 13 := by exact_mod_cast h13
    have h : Real.log 3 ≤ Real.log ((N + 1) / 2) :=
      Real.log_le_log (by norm_num) (by linarith)
    have h1 : Real.log N / 12 ≤ Real.log N / (N - 1) :=
      div_le_div_of_nonneg_left (log_pos' hN).le (by linarith) (by linarith)
    linarith
  · have h8' : (8 : ℝ) ≤ N := by exact_mod_cast h8
    have h : 3 * Real.log 2 ≤ Real.log N := by
      rw [show 3 * Real.log 2 = Real.log 8 by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num]
      exact Real.log_le_log (by norm_num) h8'
    have h1 : Real.log N - Real.log 2 ≤ Real.log ((N + 1) / 2) := by
      rw [← Real.log_div (by linarith) (by norm_num)]
      exact Real.log_le_log (by linarith) (by linarith)
    have h2 : 0 ≤ Real.log N / (N - 1) := div_nonneg (log_pos' hN).le (by linarith)
    linarith

theorem ka_tangent (hN : 2 ≤ N) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    (Real.log ((N + 1) / 2) + ((N - 1) * (N + 1) / (2 * N)) * (w - N / (N + 1))) / Real.log N ≤
      ka N w := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 := arg_pos hN hw
  refine div_le_div_of_nonneg_right ?_ (log_pos' hN).le
  have h := Real.log_le_sub_one_of_pos (mul_pos h0 (show (0 : ℝ) < (N + 1) / 2 by linarith))
  rw [Real.log_mul h0.ne' (by linarith)] at h
  have e : (1 - (1 - 1 / (N : ℝ)) * w) * ((N + 1) / 2) - 1 =
      -(((N - 1) * (N + 1) / (2 * N)) * (w - N / (N + 1))) := by
    field_simp
    ring
  rw [e] at h
  linarith

theorem integrable_of_continuous {f : (Fin N → I) → ℝ} (hf : Continuous f) : Integrable f :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

variable [NeZero N]

/-- The highest quantile. -/
def top (V : Fin N → I) : ℝ := Finset.univ.sup' Finset.univ_nonempty fun j ↦ (V j : ℝ)

theorem exists_top (V : Fin N → I) : ∃ j, top V = V j := by
  obtain ⟨j, -, h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty fun j ↦ (V j : ℝ)
  exact ⟨j, h⟩

theorem top_mem (V : Fin N → I) : top V ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨j, h⟩ := exists_top V
  rw [h]; exact (V j).2

theorem continuous_top : Continuous (top : (Fin N → I) → ℝ) :=
  Continuous.finset_sup'_apply _ fun j _ ↦ by fun_prop

theorem integral_top : ∫ V : Fin N → I, top V = N / (N + 1) := by
  rw [(integrable_of_continuous continuous_top).integral_eq_integral_Ioc_meas_le (M := 1)
    (.of_forall fun V ↦ (top_mem V).1) (.of_forall fun V ↦ (top_mem V).2)]
  have h : ∀ t ∈ Ioc (0 : ℝ) 1, volume.real {V : Fin N → I | t ≤ top V} = 1 - t ^ N := by
    intro t ht
    have e : {V : Fin N → I | t ≤ top V} = (univ.pi fun _ ↦ Iio ⟨t, ht.1.le, ht.2⟩)ᶜ := by
      ext V
      simp [top, Finset.le_sup'_iff, ← Subtype.coe_le_coe]
    rw [e, probReal_compl_eq_one_sub (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iio),
      measureReal_def, volume_pi_pi]
    simp [ENNReal.toReal_ofReal ht.1.le]
  rw [setIntegral_congr_fun measurableSet_Ioc h, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (by simp) (by simp), integral_pow]
  have : (0 : ℝ) < N + 1 := by positivity
  simp
  field_simp
  ring

/-- The best expert is better than the mean by a constant. -/
theorem best (hN : 2 ≤ N) : mean N + 1 / 12 ≤ ∫ V : Fin N → I, ka N (top V) := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL := log_pos' hN
  have hk : Continuous fun V : Fin N → I ↦ ka N (top V) :=
    (continuousOn_ka hN).comp_continuous continuous_top top_mem
  have h1 := integral_mono (integrable_of_continuous (N := N) (f := fun V ↦
    (Real.log ((N + 1) / 2) + ((N - 1) * (N + 1) / (2 * N)) * (top V - N / (N + 1))) / Real.log N)
      (by have := continuous_top (N := N); fun_prop))
    (integrable_of_continuous hk) fun V ↦ ka_tangent hN (top_mem V)
  have ht := integrable_of_continuous (continuous_top (N := N))
  have h5 : ∫ V : Fin N → I, (top V - N / (N + 1)) = 0 := by
    rw [integral_sub ht (integrable_const _), integral_top]; simp
  have h6 : Integrable fun V : Fin N → I ↦ (top V - N / (N + 1)) := ht.sub (integrable_const _)
  rw [integral_div, integral_add (integrable_const _) (h6.const_mul _), integral_const_mul,
    h5] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, mul_zero, add_zero] at h1
  refine le_trans ?_ h1
  rw [le_div_iff₀ hL, mean]
  have h3 := numeric hN
  have h4 : (1 / Real.log N - 1 / (N - 1) + 1 / 12) * Real.log N =
      1 + Real.log N / 12 - Real.log N / (N - 1) := by
    rw [add_mul, sub_mul, div_mul_cancel₀ _ hL.ne']; ring
  linarith

end HonestForecasters
