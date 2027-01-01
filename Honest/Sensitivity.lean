module

public import Honest.Skill
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Honest probabilities react little to skill

Averaged over the hard distribution, the selected expert has nearly the mean skill.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped unitInterval

namespace HonestForecasters

variable {N T n : ℕ}

theorem measurePreserving_update (i : Fin N) :
    MeasurePreserving (fun q : (Fin N → I) × I ↦ Function.update q.1 i q.2)
      (volume.prod volume) volume := by
  have hm : Measurable fun q : (Fin N → I) × I ↦ Function.update q.1 i q.2 :=
    (Continuous.update continuous_fst i continuous_snd).measurable
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have e : (fun q : (Fin N → I) × I ↦ Function.update q.1 i q.2) ⁻¹' univ.pi s =
      (univ.pi (Function.update s i univ)) ×ˢ s i := by
    ext ⟨V, v⟩
    simp only [mem_preimage, mem_pi, mem_univ, true_implies, mem_prod]
    constructor
    · refine fun h ↦ ⟨fun j ↦ ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [hj] using h1 j
  rw [e, Measure.prod_prod, volume_pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j ↦ volume (s j)) (Finset.mem_univ i), Function.update_self,
    measure_univ, one_mul, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Draw one coordinate again. -/
theorem integral_resample (i : Fin N) {F : (Fin N → I) → ℝ} (hF : Continuous F) :
    ∫ V, F V = ∫ V : Fin N → I, ∫ v : I, F (Function.update V i v) := by
  have hc : Continuous fun q : (Fin N → I) × I ↦ F (Function.update q.1 i q.2) :=
    hF.comp (Continuous.update continuous_fst i continuous_snd)
  have h := integral_map (μ := volume.prod volume)
    (measurePreserving_update i).measurable.aemeasurable (f := F) hF.aestronglyMeasurable
  rw [(measurePreserving_update i).map_eq] at h
  rw [h]
  exact integral_prod _ (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem continuous_ml {Z : Type*} [TopologicalSpace Z] (F : (Fin n → Row N) → ℝ)
    {μ : Z → Fin n → Row N →₀ ℝ} (hμ : ∀ s a, Continuous fun z ↦ μ z s a) :
    Continuous fun z ↦ ml n F (μ z) := by
  simp only [ml_eq_sum]
  exact continuous_finsetSum _ fun h _ ↦
    (continuous_finsetProd _ fun s _ ↦ hμ s (h s)).mul continuous_const

theorem continuous_update_slot {Z : Type*} [TopologicalSpace Z] {μ : Z → Fin n → Row N →₀ ℝ}
    {ν : Z → Row N →₀ ℝ} (hμ : ∀ s a, Continuous fun z ↦ μ z s a)
    (hν : ∀ a, Continuous fun z ↦ ν z a) (s₀ s : Fin n) (a : Row N) :
    Continuous fun z ↦ Function.update (μ z) s₀ (ν z) s a := by
  by_cases h : s = s₀
  · subst h; simpa using hν a
  · simpa [h] using hμ s a

theorem continuous_rowlaw {Z : Type*} [TopologicalSpace Z] {x : Z → Fin N → ℝ}
    (hx : ∀ j, Continuous fun z ↦ x z j) (a : Row N) : Continuous fun z ↦ rowlaw (x z) a := by
  simp only [rowlaw_apply]
  refine continuous_finsetProd _ fun j _ ↦ ?_
  cases a j
  · exact continuous_const.sub (hx j)
  · exact hx j

/-- The probabilities of good bits. -/
def pV (d : ℝ) (V : Fin N → I) : Fin N → ℝ := fun j ↦ 1 / 2 + d * ka N (V j)

theorem pV_update (d : ℝ) (V : Fin N → I) (i : Fin N) (v : I) :
    pV d (Function.update V i v) = Function.update (pV d V) i (1 / 2 + d * ka N v) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [pV]
  · simp [pV, hj]

theorem continuous_pV (hN : 2 ≤ N) (d : ℝ) (j : Fin N) :
    Continuous fun V : Fin N → I ↦ pV d V j :=
  continuous_const.add (continuous_const.mul ((continuous_ka hN).comp (continuous_apply j)))

theorem continuous_xg (hN : 2 ≤ N) (d c : ℝ) (S : Fin N → Bool) (g : Bool) (j : Fin N) :
    Continuous fun V : Fin N → I ↦ xg (pV d V) S c g j :=
  (continuous_pV hN d j).add continuous_const

theorem continuous_rl (hN : 2 ≤ N) (d c : ℝ) (S : Fin N → Bool) (a : Row N) :
    Continuous fun V : Fin N → I ↦ rl (pV d V) S c a := by
  simp only [rl, sum_apply, smul_apply, smul_eq_mul]
  exact continuous_finsetSum _ fun g _ ↦
    continuous_const.mul (continuous_rowlaw (continuous_xg hN d c S g) a)

theorem continuous_rh (hN : 2 ≤ N) (d c : ℝ) (S : Fin N → Bool) (a : Row N) :
    Continuous fun V : Fin N → I ↦ rh (pV d V) S c a := by
  simp only [rh, sum_apply, smul_apply, smul_eq_mul]
  exact continuous_finsetSum _ fun g _ ↦
    continuous_const.mul (continuous_rowlaw (continuous_xg hN d c S g) a)

theorem continuous_rlo (hN : 2 ≤ N) (d c : ℝ) (S : Fin N → Bool) (i : Fin N) (a : Row N) :
    Continuous fun V : Fin N → I ↦ rlo i (pV d V) S c a := by
  simp only [rlo, sum_apply, smul_apply, smul_eq_mul]
  refine continuous_finsetSum _ fun g _ ↦
    continuous_const.mul (continuous_rowlaw (fun j ↦ ?_) a)
  by_cases hj : j = i
  · subst hj; simp only [Function.update_self]; exact continuous_const
  · simpa [hj] using continuous_xg hN d c S g j

variable (K : Kernel N T)

/-- The probability that `i` is selected after `n` rounds. -/
def Pr (n : ℕ) (d c : ℝ) (i : Fin N) (V : Fin N → I) (S : Fin N → Bool) : ℝ :=
  ml n (K.P n i) fun _ ↦ rl (pV d V) S c

/-- The covariance of that event with the sum of the common signs. -/
def Cv (n : ℕ) (d c : ℝ) (i : Fin N) (V : Fin N → I) (S : Fin N → Bool) : ℝ :=
  ∑ s, ml n (K.P n i) (Function.update (fun _ ↦ rl (pV d V) S c) s (rh (pV d V) S c))

/-- The effect of the bits of `i` on that probability. -/
def Ef (n : ℕ) (d c : ℝ) (i : Fin N) (V : Fin N → I) (S : Fin N → Bool) : ℝ :=
  ∑ s, ml n (K.P n i)
    (Function.update (fun _ ↦ rlo i (pV d V) S c + pV d V i • Dl i) s (Dl i))

variable {K} {d c : ℝ}

theorem continuous_Pr (hN : 2 ≤ N) (i : Fin N) (S : Fin N → Bool) :
    Continuous fun V ↦ Pr K n d c i V S :=
  continuous_ml _ fun _ a ↦ continuous_rl hN d c S a

theorem continuous_Cv (hN : 2 ≤ N) (i : Fin N) (S : Fin N → Bool) :
    Continuous fun V ↦ Cv K n d c i V S :=
  continuous_finsetSum _ fun s _ ↦ continuous_ml _ fun s' a ↦
    continuous_update_slot (fun _ a ↦ continuous_rl hN d c S a) (continuous_rh hN d c S) s s' a

theorem continuous_Ef (hN : 2 ≤ N) (i : Fin N) (S : Fin N → Bool) :
    Continuous fun V ↦ Ef K n d c i V S :=
  continuous_finsetSum _ fun s _ ↦ continuous_ml _ fun s' a ↦
    continuous_update_slot (fun _ a ↦ by
      simp only [add_apply, smul_apply, smul_eq_mul]
      exact (continuous_rlo hN d c S i a).add ((continuous_pV hN d i).mul continuous_const))
      (fun _ ↦ continuous_const) s s' a

theorem integral_Pr (hN : 2 ≤ N) (hn : n ≤ T) (i : Fin N) (S : Fin N → Bool) :
    ∫ V, (ka N (V i) - mean N) * Pr K n d c i V S = d * ∫ V, wt N (V i) * Ef K n d c i V S := by
  have h1 : Continuous fun V : Fin N → I ↦ (ka N (V i) - mean N) * Pr K n d c i V S :=
    (((continuous_ka hN).comp (continuous_apply i)).sub continuous_const).mul
      (continuous_Pr hN i S)
  have h2 : Continuous fun V : Fin N → I ↦ wt N (V i) * Ef K n d c i V S :=
    ((continuous_wt hN).comp (continuous_apply i)).mul (continuous_Ef hN i S)
  rw [integral_resample i h1, integral_resample i h2, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun V ↦ ?_)
  have h3 : ∀ y, rlo i (Function.update (pV d V) i y) S c = rlo i (pV d V) S c := fun y ↦ by
    have := rlo_update (p := pV d V) (S := S) (c := c) i y (S i)
    rwa [Function.update_eq_self] at this
  have h4 := stein hN
    (f := fun t ↦ ml n (K.P n i) fun _ ↦ rlo i (pV d V) S c + t • Dl i)
    (f' := fun t ↦ ∑ s, ml n (K.P n i)
      (Function.update (fun _ ↦ rlo i (pV d V) S c + t • Dl i) s (Dl i)))
    (hasDerivAt_ml _ _ _)
    (continuous_finsetSum _ fun s _ ↦ continuous_ml _ fun s' a ↦
      continuous_update_slot (fun _ a ↦ by
        simp only [add_apply, smul_apply, smul_eq_mul]
        exact continuous_const.add (continuous_id.mul continuous_const))
        (fun _ ↦ continuous_const) s s' a) (1 / 2) d
  simp only [Pr, Ef, ml_rl_all K hn i, Function.update_self, pV_update, h3]
  exact h4

theorem sum_Cv (hn : n ≤ T) (i : Fin N) (V : Fin N → I) :
    ∑ S : Fin N → Bool, sgn (S i) * Cv K n d c i V S = c * ∑ S, Ef K n d c i V S := by
  have h := sum_update i fun S : Fin N → Bool ↦ sgn (S i) * Cv K n d c i V S
  simp only [Function.update_self] at h
  have h1 : ∀ S : Fin N → Bool, ∑ τ, sgn τ * Cv K n d c i V (Function.update S i τ) =
      2 * c * Ef K n d c i V S := fun S ↦ sum_sign K hn i (p := pV d V) (S := S) (c := c)
  simp only [h1, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum] at h
  linarith

theorem xg_mem (hN : 2 ≤ N) (hd : 0 ≤ d) (hc : 0 ≤ c) (hdc : d + c ≤ 1 / 2) (V : Fin N → I)
    (S : Fin N → Bool) (g : Bool) (j : Fin N) : xg (pV d V) S c g j ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h1, h2⟩ := ka_mem hN (V j).2
  have h3 := mul_nonneg hd h1
  have h4 := mul_le_of_le_one_right hd h2
  unfold xg pV
  cases g <;> cases S j <;> simp only [sgn, ite_true, Bool.false_eq_true, ite_false] <;>
    constructor <;> linarith

theorem abs_sum_Cv_le (hN : 2 ≤ N) (hn : n ≤ T) (hd : 0 ≤ d) (hc : 0 ≤ c) (hdc : d + c ≤ 1 / 2)
    (V : Fin N → I) (S : Fin N → Bool) :
    ∑ i, wt N (V i) * sgn (S i) * Cv K n d c i V S ≤ 1 / Real.log N * Real.sqrt n := by
  have h1 : ∑ i, wt N (V i) * sgn (S i) * Cv K n d c i V S =
      ∑ s, ml n (fun h ↦ ∑ i, wt N (V i) * sgn (S i) * K.P n i h)
        (Function.update (fun _ ↦ rl (pV d V) S c) s (rh (pV d V) S c)) := by
    simp only [ml_sum, Cv, Finset.mul_sum]
    exact Finset.sum_comm
  rw [h1]
  refine (le_abs_self _).trans (abs_sum_rh_le (xg_mem hN hd hc hdc V S) fun h ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i, |wt N (V i) * sgn (S i) * K.P n i h| ≤ ∑ i, 1 / Real.log N * K.P n i h := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hs : |sgn (S i)| = 1 := by cases S i <;> norm_num [sgn]
        rw [abs_mul, abs_mul, hs, mul_one, abs_of_nonneg (K.nonneg n hn i h)]
        exact mul_le_mul_of_nonneg_right (abs_wt_le hN (V i).2) (K.nonneg n hn i h)
    _ = _ := by rw [← Finset.mul_sum, K.sum_one n hn, mul_one]

/-- On average the selected expert is hardly better than the mean. -/
theorem sensitivity (hN : 2 ≤ N) (hn : n ≤ T) (hd : 0 ≤ d) (hc : 0 < c) (hdc : d + c ≤ 1 / 2) :
    ∑ S : Fin N → Bool, ∫ V, ∑ i, (ka N (V i) - mean N) * Pr K n d c i V S ≤
      2 ^ N * (d / c * (1 / Real.log N * Real.sqrt n)) := by
  have hi1 : ∀ (S : Fin N → Bool) i,
      Integrable fun V : Fin N → I ↦ (ka N (V i) - mean N) * Pr K n d c i V S := fun S i ↦
    integrable_of_continuous ((((continuous_ka hN).comp (continuous_apply i)).sub
      continuous_const).mul (continuous_Pr hN i S))
  have hw : ∀ i, Continuous fun V : Fin N → I ↦ wt N (V i) := fun i ↦
    (continuous_wt hN).comp (continuous_apply i)
  have hi2 : ∀ (S : Fin N → Bool) i,
      Integrable fun V : Fin N → I ↦ wt N (V i) * Ef K n d c i V S := fun S i ↦
    integrable_of_continuous ((hw i).mul (continuous_Ef hN i S))
  have hi3 : ∀ (S : Fin N → Bool) i,
      Integrable fun V : Fin N → I ↦ wt N (V i) * sgn (S i) * Cv K n d c i V S := fun S i ↦
    integrable_of_continuous (((hw i).mul continuous_const).mul (continuous_Cv hN i S))
  have h1 : ∑ S : Fin N → Bool, ∫ V, ∑ i, (ka N (V i) - mean N) * Pr K n d c i V S =
      d * ∑ i, ∫ V, ∑ S : Fin N → Bool, wt N (V i) * Ef K n d c i V S := by
    simp only [integral_finsetSum _ fun i _ ↦ hi1 _ i, integral_Pr hN hn]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun S _ ↦ hi2 S i, Finset.mul_sum]
  have h2 : ∀ i, ∫ V, ∑ S : Fin N → Bool, wt N (V i) * Ef K n d c i V S =
      c⁻¹ * ∫ V, ∑ S : Fin N → Bool, wt N (V i) * sgn (S i) * Cv K n d c i V S := by
    intro i
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun V ↦ ?_)
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [sum_Cv hn]
    field_simp
  have h3 : ∑ i, ∫ V, ∑ S : Fin N → Bool, wt N (V i) * sgn (S i) * Cv K n d c i V S =
      ∑ S : Fin N → Bool, ∫ V, ∑ i, wt N (V i) * sgn (S i) * Cv K n d c i V S := by
    simp only [integral_finsetSum _ fun i _ ↦ hi3 _ i,
      fun i ↦ integral_finsetSum Finset.univ fun S _ ↦ hi3 S i]
    exact Finset.sum_comm
  rw [h1, Finset.sum_congr rfl fun i _ ↦ h2 i, ← Finset.mul_sum, h3, ← mul_assoc, ← div_eq_mul_inv,
    mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hd hc.le)
  calc _ ≤ ∑ S : Fin N → Bool, 1 / Real.log N * Real.sqrt n := by
        refine Finset.sum_le_sum fun S _ ↦ ?_
        have h := integral_mono (integrable_finsetSum Finset.univ fun i _ ↦ hi3 S i)
          (integrable_const (1 / Real.log N * Real.sqrt n))
          fun V ↦ abs_sum_Cv_le hN hn hd hc.le hdc V S
        simpa using h
    _ = _ := by simp

end HonestForecasters
