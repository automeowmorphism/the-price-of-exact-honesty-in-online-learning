module

public import Honest.Gain

/-!
# The extra predictions as probability transfers

The predictions are affine in each past loss of their two experts, and they and their slopes are
small compared with the product of the exponential weights.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N T : ℕ} {i a : Fin N} {x : ℕ → Fin N → ℝ}

/-! ## Changing one loss -/

theorem smp_congr {x' : ℕ → Fin N → ℝ} {s : ℕ} (h : ∀ r, r ≠ s → x' r = x r) (ω : Fin T → Fin 5)
    (v : Fin N → ℝ) :
    Function.update (smp i a x' ω) s v = Function.update (smp i a x ω) s v := by
  funext r
  by_cases hr : r = s
  · subst hr; simp
  · rw [Function.update_of_ne hr, Function.update_of_ne hr]; simp only [smp, h r hr]

theorem Ev_split {s : ℕ} (hs : s < T) (φ : (ℕ → Fin N → ℝ) → ℝ) :
    5 * Ev T i a x φ = ∑ ω : Fin T → Fin 5,
      (∏ r ∈ Finset.univ.erase (⟨s, hs⟩ : Fin T), ewt i a (x r) (ω r)) *
        ∑ c, ewt i a (x s) c * φ (Function.update (smp i a x ω) s (vl i a (x s) c)) := by
  have h := pE_split (fun r : Fin T ↦ ewt i a (x r)) ⟨s, hs⟩ fun ω ↦ φ (smp i a x ω)
  simp only [smp_update, Fintype.card_fin] at h
  exact_mod_cast h

/-- A function that ignores round `s` does not see the losses of round `s`. -/
theorem Ev_free {x' : ℕ → Fin N → ℝ} {s : ℕ} (hs : s < T) (h : ∀ r, r ≠ s → x' r = x r)
    {φ : (ℕ → Fin N → ℝ) → ℝ} (hφ : ∀ y v, φ (Function.update y s v) = φ y) :
    Ev T i a x' φ = Ev T i a x φ := by
  have h5 : (5 : ℝ) ≠ 0 := by norm_num
  refine mul_left_cancel₀ h5 ?_
  rw [Ev_split hs, Ev_split hs]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have e : φ (smp i a x' ω) = φ (smp i a x ω) := by
    rw [← hφ (smp i a x' ω) 0, smp_congr h, hφ]
  simp only [hφ, ← Finset.sum_mul, sum_ewt, one_mul, e]
  congr 1
  refine Finset.prod_congr rfl fun r hr ↦ ?_
  rw [h r fun h' ↦ Finset.ne_of_mem_erase hr (Fin.ext h')]

/-- The slope in the loss of `u` in round `s`. -/
def evSlope (T : ℕ) (i a : Fin N) (x : ℕ → Fin N → ℝ) (φ : (ℕ → Fin N → ℝ) → ℝ) (s : ℕ)
    (u : Fin N) : ℝ :=
  Ev T i a x fun y ↦ 1 / 3 * (φ (Function.update y s (bv u 3)) - φ (Function.update y s 0))

theorem evSlope_congr {x' : ℕ → Fin N → ℝ} {s : ℕ} (hs : s < T) (h : ∀ r, r ≠ s → x' r = x r)
    (φ : (ℕ → Fin N → ℝ) → ℝ) (u : Fin N) : evSlope T i a x' φ s u = evSlope T i a x φ s u :=
  Ev_free hs h fun y v ↦ by simp only [Function.update_idem]

theorem Ev_change (hia : i ≠ a) {s : ℕ} (hs : s < T) {u : Fin N} (hu : u = i ∨ u = a) (y : ℝ)
    (φ : (ℕ → Fin N → ℝ) → ℝ) :
    Ev T i a (Function.update x s (Function.update (x s) u y)) φ =
      Ev T i a x φ + (y - x s u) * evSlope T i a x φ s u := by
  set x' := Function.update x s (Function.update (x s) u y) with hx'
  have h : ∀ r, r ≠ s → x' r = x r := fun r hr ↦ Function.update_of_ne hr _ _
  have hxs : x' s = Function.update (x s) u y := Function.update_self _ _ _
  have hr : rest i a (x' s) = rest i a (x s) := by
    funext w
    rw [hxs]; simp only [rest]
    split_ifs with hw
    · rfl
    · rw [Function.update_of_ne]
      rintro rfl; exact hw hu
  have hv : vl i a (x' s) = vl i a (x s) := by rw [vl, vl, hr]
  have h5 : (5 : ℝ) ≠ 0 := by norm_num
  refine mul_left_cancel₀ h5 ?_
  rw [mul_add, mul_left_comm, evSlope, Ev_split hs, Ev_split hs, Ev_split hs, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hp : ∏ r ∈ Finset.univ.erase (⟨s, hs⟩ : Fin T), ewt i a (x' r) (ω r) =
      ∏ r ∈ Finset.univ.erase (⟨s, hs⟩ : Fin T), ewt i a (x r) (ω r) :=
    Finset.prod_congr rfl fun r hr ↦ by
      rw [h r fun h' ↦ Finset.ne_of_mem_erase hr (Fin.ext h')]
  simp only [hp, hv, smp_congr h, Function.update_idem, ← Finset.sum_mul, sum_ewt, one_mul]
  rw [mul_left_comm, ← mul_add]
  congr 1
  simp only [Fin.sum_univ_succ, ewt, vl, hxs]
  rcases hu with rfl | rfl
  · simp [Function.update_of_ne hia.symm]; ring
  · simp [Function.update_of_ne hia]; ring

/-- Losses that vanish have the estimate zero. -/
theorem Ev_zero_round {s : ℕ} (hs : s < T) (hx : x s = 0) (φ : (ℕ → Fin N → ℝ) → ℝ) :
    Ev T i a x (fun y ↦ φ (Function.update y s 0)) = Ev T i a x φ := by
  have hr : rest i a (0 : Fin N → ℝ) = 0 := by funext w; simp [rest]
  rw [Ev_resample hs φ]
  congr 1; funext y
  rw [hx]
  simp only [Fin.sum_univ_succ, ewt, vl, hr]
  simp
  ring

/-! ## The size of the predictions -/

/-- The prediction on one path. -/
def onPath (r θ : ℝ) (ξ : Fin N → ℝ) (i j : Fin N) (n : ℕ) (y : ℕ → Fin N → ℝ) : ℝ :=
  fv (16 * r) θ i j y n * ((walk r ξ i j y n).re / r)

section
variable [NeZero N] {θ r : ℝ} (hp : PathSmall N T r θ)
include hp

theorem abs_pred_le (hia : i ≠ a) (hx : ∀ s j, x s j ∈ Set.Icc (0 : ℝ) 1) (ξ : Fin N → ℝ) {n : ℕ}
    (hn : n ≤ T) : |pred T r θ ξ i a x n| ≤ 3 * (q θ (cum x n) i * q θ (cum x n) a) := by
  have hr := hp.rad
  have h1 := (Ev_fv_mem (T := T) hia hx hp.theta.le (R := 16 * r) (by positivity)
    (by linarith [hp.prod_le]) hp.rounds i a hn).2
  have h2 : ∀ y, |onPath r θ ξ i a n y| ≤ fv (16 * r) θ i a y n := fun y ↦ by
    have h3 := (Complex.abs_re_le_norm _).trans (norm_walk_le ξ i a y n hr)
    rw [onPath, abs_mul, abs_of_pos (fv_pos _ _ _ _), abs_div, abs_of_pos hr]
    exact mul_le_of_le_one_right (fv_pos _ _ _ _).le ((div_le_one hr).2 h3)
  have h3 := Ev_mono (T := T) (i := i) (a := a) hx fun y _ ↦ (abs_le.1 (h2 y)).2
  have h4 := Ev_mono (T := T) (i := i) (a := a) hx fun y _ ↦
    (show (-1) * fv (16 * r) θ i a y n ≤ onPath r θ ξ i a n y by linarith [(abs_le.1 (h2 y)).1])
  rw [Ev_mul] at h4
  have e : pred T r θ ξ i a x n = Ev T i a x (onPath r θ ξ i a n) := rfl
  rw [e]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Two estimates that differ in one round give close predictions. -/
theorem abs_onPath_sub_le (ξ : Fin N → ℝ) (y : ℕ → Fin N → ℝ) (u : Fin N) {s n : ℕ} (hs : s < n) :
    |onPath r θ ξ i a n (Function.update y s (bv u 3)) -
      onPath r θ ξ i a n (Function.update y s 0)| ≤
      4 * (1 + r * ∑ h, |ξ h|) / r * fv (16 * r) θ i a (Function.update y s 0) n := by
  have hr := hp.rad
  have hθ := hp.theta
  have hpr := hp.prod_le
  have hR : 0 < 16 * r := by positivity
  set y' := Function.update y s (bv u 3) with hy'
  set y0 := Function.update y s 0 with hy0
  have hlt : ∀ m < s, y' m = y0 m := fun m hm ↦ by
    rw [hy', hy0, Function.update_of_ne hm.ne, Function.update_of_ne hm.ne]
  have hge : ∀ m, s + 1 ≤ m → y' m = y0 m := fun m hm ↦ by
    rw [hy', hy0, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have hs' : y' s = bv u 3 := Function.update_self _ _ _
  have hs0 : y0 s = 0 := Function.update_self _ _ _
  have hbv : ∀ h, |(bv u 3 : Fin N → ℝ) h| ≤ 3 := fun h ↦ by
    by_cases hh : h = u
    · subst hh; simp
    · simp [Pi.single_eq_of_ne hh]
  have hbd : ∀ m h : Fin N, |(bv u 3 : Fin N → ℝ) m - (bv u 3 : Fin N → ℝ) h| ≤ 3 := fun m h ↦ by
    have h0 : ∀ h, 0 ≤ (bv u 3 : Fin N → ℝ) h := fun h ↦ by
      by_cases hh : h = u
      · subst hh; simp
      · simp [Pi.single_eq_of_ne hh]
    exact abs_le.2 ⟨by linarith [h0 m, (abs_le.1 (hbv h)).2], by linarith [h0 h, (abs_le.1 (hbv m)).2]⟩
  -- the walks
  have hw : ∀ (R : ℝ), 0 < R → ∀ (ξ : Fin N → ℝ) (m h : Fin N),
      ‖walk R ξ m h y' n - walk R ξ m h y0 n‖ ≤ 3 * (∑ h, |ξ h|) * R + 3 := by
    intro R hR ξ m h
    refine (norm_walk_sub_le ξ m h n hR hge (by omega)).trans ?_
    rw [walk, walk, walk_congr R ξ m h s hlt, hs', hs0, rot_zero, one_mul]
    set w := walk R ξ m h y0 s
    have e : rot ξ (bv u 3) * clamp R (w + (((bv u 3 : Fin N → ℝ) m -
        (bv u 3 : Fin N → ℝ) h : ℝ) : ℂ)) - clamp R (w + (((0 : Fin N → ℝ) m -
          (0 : Fin N → ℝ) h : ℝ) : ℂ)) =
        (rot ξ (bv u 3) - 1) * clamp R (w + (((bv u 3 : Fin N → ℝ) m -
          (bv u 3 : Fin N → ℝ) h : ℝ) : ℂ)) +
        (clamp R (w + (((bv u 3 : Fin N → ℝ) m - (bv u 3 : Fin N → ℝ) h : ℝ) : ℂ)) -
          clamp R (w + (((0 : Fin N → ℝ) m - (0 : Fin N → ℝ) h : ℝ) : ℂ))) := by ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul (norm_rot_sub_one_le ξ _ hbv) (norm_clamp_le hR _) (norm_nonneg _)
        (by positivity)
    · refine (norm_clamp_sub_le hR _ _).trans ?_
      rw [add_sub_add_left_eq_sub, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      simpa using hbd m h
  -- the followed differences and the weights
  have hcum : ∀ h, cum y' n h - cum y0 n h = (bv u 3 : Fin N → ℝ) h := by
    intro h
    have hmem : s ∈ Finset.range n := Finset.mem_range.2 hs
    rw [cum, cum, ← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ y0 hmem, hs', hs0,
      Finset.sum_congr rfl fun m hm ↦ show y' m = y0 m by
        rw [hy', hy0, Function.update_of_ne (Finset.ne_of_mem_erase hm),
          Function.update_of_ne (Finset.ne_of_mem_erase hm)]]
    simp
  have hfol : ∀ m h, |fol (16 * r) m h y' n - fol (16 * r) m h y0 n| ≤ 6 := by
    intro m h
    have h1 := (Complex.abs_re_le_norm _).trans (hw (16 * r) hR 0 m h)
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero, zero_mul, zero_add,
      Complex.sub_re] at h1
    have h2 := abs_le.1 h1
    have h3 := abs_le.1 (hbd m h)
    rw [← hcum, ← hcum] at h3
    simp only [fol]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hfw : ∀ m, fw (16 * r) θ m y' n ≤ Real.exp (6 * θ) * fw (16 * r) θ m y0 n ∧
      fw (16 * r) θ m y0 n ≤ Real.exp (6 * θ) * fw (16 * r) θ m y' n := by
    intro m
    constructor <;> refine inv_sum_exp_le fun h ↦ ?_ <;>
      nlinarith [(abs_le.1 (hfol m h)).1, (abs_le.1 (hfol m h)).2]
  set v' := fv (16 * r) θ i a y' n with hv'
  set v0 := fv (16 * r) θ i a y0 n with hv0
  have hv0p : 0 < v0 := fv_pos _ _ _ _
  have hvp : 0 < v' := fv_pos _ _ _ _
  have e12 : Real.exp (6 * θ) * Real.exp (6 * θ) = Real.exp (12 * θ) := by
    rw [← Real.exp_add]; congr 1; ring
  have hv1 : v' ≤ Real.exp (12 * θ) * v0 := by
    refine (mul_le_mul (hfw i).1 (hfw a).1 (fw_pos _ _ _).le
      (mul_pos (Real.exp_pos _) (fw_pos _ _ _)).le).trans (le_of_eq ?_)
    rw [mul_mul_mul_comm, e12]; rfl
  have hv2 : v0 ≤ Real.exp (12 * θ) * v' := by
    refine (mul_le_mul (hfw i).2 (hfw a).2 (fw_pos _ _ _).le
      (mul_pos (Real.exp_pos _) (fw_pos _ _ _)).le).trans (le_of_eq ?_)
    rw [mul_mul_mul_comm, e12]; rfl
  have he : Real.exp (12 * θ) ≤ 1 + 24 * θ := by
    have h1 := Real.abs_exp_sub_one_le (x := 12 * θ) (by
      rw [abs_of_nonneg (by positivity)]; linarith [hp.le])
    rw [abs_of_nonneg (show 0 ≤ 12 * θ by positivity)] at h1
    linarith [(abs_le.1 h1).2]
  have hvd : |v' - v0| ≤ 24 * θ * v0 := by
    have h1 := hv1.trans (mul_le_mul_of_nonneg_right he hv0p.le)
    rcases le_total v0 v' with h | h
    · rw [abs_of_nonneg (by linarith)]; linarith
    · have h2 := hv2.trans (mul_le_mul_of_nonneg_right he hvp.le)
      rw [abs_of_nonpos (by linarith)]
      have := mul_le_mul_of_nonneg_left h (show 0 ≤ 24 * θ by positivity)
      linarith
  set w' := walk r ξ i a y' n
  set w0 := walk r ξ i a y0 n
  set μ := ∑ h, |ξ h|
  have e : onPath r θ ξ i a n y' - onPath r θ ξ i a n y0 =
      (v' - v0) * (w'.re / r) + v0 * ((w' - w0).re / r) := by
    simp only [onPath, Complex.sub_re]; ring
  have h1 : |w'.re / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    exact (Complex.abs_re_le_norm _).trans (norm_walk_le ξ i a y' n hr)
  have h2 : |(w' - w0).re / r| ≤ 3 * (1 + r * μ) / r := by
    rw [abs_div, abs_of_pos hr]
    refine div_le_div_of_nonneg_right ?_ hr.le
    linarith [(Complex.abs_re_le_norm _).trans (hw r hr ξ i a)]
  have h3 : 24 * θ ≤ (1 + r * μ) / r := by
    rw [le_div_iff₀ hr]
    have : 0 ≤ r * μ := mul_nonneg hr.le (Finset.sum_nonneg fun h _ ↦ abs_nonneg _)
    linarith
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos hv0p]
  have h4 := mul_le_mul hvd h1 (abs_nonneg _) (by positivity)
  have h5 := mul_le_mul_of_nonneg_left h2 hv0p.le
  have h6 := mul_le_mul_of_nonneg_right h3 hv0p.le
  have e2 : 4 * (1 + r * μ) / r * v0 = (1 + r * μ) / r * v0 + v0 * (3 * (1 + r * μ) / r) := by ring
  rw [e2]
  linarith

/-- The slopes of the predictions are small compared with the weights. -/
theorem abs_pred_slope_le (hia : i ≠ a) (hx : ∀ s j, x s j ∈ Set.Icc (0 : ℝ) 1) (ξ : Fin N → ℝ)
    {s n : ℕ} (hs : s < n) (hn : n ≤ T) (u : Fin N) :
    |evSlope T i a x (onPath r θ ξ i a n) s u| ≤ 4 * (1 + r * ∑ h, |ξ h|) / r *
      (q θ (cum (Function.update x s 0) n) i * q θ (cum (Function.update x s 0) n) a) := by
  have hr := hp.rad
  have hμ : 0 ≤ r * ∑ h, |ξ h| := mul_nonneg hr.le (Finset.sum_nonneg fun h _ ↦ abs_nonneg _)
  set b := 4 * (1 + r * ∑ h, |ξ h|) / r with hb
  have hb0 : 0 ≤ b := by positivity
  set x0 := Function.update x s 0 with hx0
  have hx0' : ∀ s j, x0 s j ∈ Set.Icc (0 : ℝ) 1 := fun r j ↦ by
    by_cases h : r = s
    · subst h; simp [hx0]
    · rw [hx0, Function.update_of_ne h]; exact hx r j
  have hsT : s < T := by omega
  have h1 : Ev T i a x (fun y ↦ fv (16 * r) θ i a (Function.update y s 0) n) ≤
      3 * (q θ (cum x0 n) i * q θ (cum x0 n) a) := by
    rw [← Ev_free (x' := x0) hsT (fun r hr ↦ Function.update_of_ne hr _ _)
      (fun y v ↦ by rw [Function.update_idem]),
      Ev_zero_round hsT (Function.update_self _ _ _) fun y ↦ fv (16 * r) θ i a y n]
    exact (Ev_fv_mem (T := T) hia hx0' hp.theta.le (R := 16 * r) (by positivity)
      (by linarith [hp.prod_le]) hp.rounds i a hn).2
  have h2 : ∀ y, -(b * fv (16 * r) θ i a (Function.update y s 0) n) ≤
      onPath r θ ξ i a n (Function.update y s (bv u 3)) -
        onPath r θ ξ i a n (Function.update y s 0) ∧
      onPath r θ ξ i a n (Function.update y s (bv u 3)) -
        onPath r θ ξ i a n (Function.update y s 0) ≤
        b * fv (16 * r) θ i a (Function.update y s 0) n :=
    fun y ↦ abs_le.1 (abs_onPath_sub_le (i := i) (a := a) hp ξ y u hs)
  have h3 := Ev_mono (T := T) (i := i) (a := a) hx (φ := fun y ↦
    1 / 3 * (onPath r θ ξ i a n (Function.update y s (bv u 3)) -
      onPath r θ ξ i a n (Function.update y s 0)))
    (ψ := fun y ↦ b / 3 * fv (16 * r) θ i a (Function.update y s 0) n)
    fun y _ ↦ by linarith [(h2 y).2]
  have h4 := Ev_mono (T := T) (i := i) (a := a) hx (ψ := fun y ↦
    1 / 3 * (onPath r θ ξ i a n (Function.update y s (bv u 3)) -
      onPath r θ ξ i a n (Function.update y s 0)))
    (φ := fun y ↦ -(b / 3) * fv (16 * r) θ i a (Function.update y s 0) n)
    fun y _ ↦ by linarith [(h2 y).1]
  rw [Ev_mul (φ := fun y ↦ fv (16 * r) θ i a (Function.update y s 0) n)] at h3 h4
  have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ b / 3 by positivity)
  rw [evSlope]
  exact abs_le.2 ⟨by linarith, by linarith⟩

end

end HonestForecasters
