module

public import Honest.Averaging

/-!
# The lower bound
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped unitInterval

namespace HonestForecasters

variable {N T : ℕ}

theorem sum_Pr {K : Kernel N T} {n : ℕ} (hN : 2 ≤ N) (hn : n ≤ T) {d c : ℝ} (hd : 0 ≤ d)
    (hc : 0 ≤ c) (hdc : d + c ≤ 1 / 2) (V : Fin N → I) (S : Fin N → Bool) :
    ∑ i, Pr K n d c i V S = 1 := by
  have h := ml_sum Finset.univ (fun _ ↦ 1) (fun i ↦ K.P n i) fun _ ↦ rl (pV d V) S c
  simp only [one_mul, K.sum_one n hn] at h
  exact h.symm.trans (ml_const_prob 1 fun _ ↦ isProb_rl (xg_mem hN hd hc hdc V S))

/-- For fixed skills and signs, bounded regret bounds the skill that the mechanism misses. -/
theorem skill_le {ℓ : Loss} (hℓ : ℓ.StrictlyProper) {hN : 2 ≤ N} {A : Mechanism N T} {R : ℝ}
    (hR0 : 0 ≤ R) (hR : ∀ a, regret ℓ hN A a ≤ R) {K : Kernel N T} {φ : ℕ → ℕ}
    (hφ : ∀ m, 0 < φ m)
    (hK : ∀ n (hn : n ≤ T) i b, Tendsto (fun m ↦ PM A (φ m) i hn b) atTop (nhds (K.P n i b)))
    {d c : ℝ} (hd : 0 ≤ d) (hc : 0 ≤ c) (hdc : d + c ≤ 1 / 2) (V : Fin N → I) (S : Fin N → Bool)
    (J : Fin N) :
    d * ∑ t : Fin T, (ka N (V J) - mean N -
      ∑ i, (ka N (V i) - mean N) * Pr K t d c i V S) ≤ R / ℓ.delta := by
  have hδ := delta_pos hℓ
  set ν := rl (pV d V) S c with hν
  have hνp : IsProb ν := isProb_rl (xg_mem hN hd hc hdc V S)
  let q : ℕ → Fin T → Fin N → ℝ := fun m t i ↦ ml t (fun b ↦ PM A (φ m) i t.isLt.le b) fun _ ↦ ν
  have hq : ∀ t i, Tendsto (fun m ↦ q m t i) atTop (nhds (Pr K t d c i V S)) := by
    intro t i
    simp only [q, Pr, ml_eq_sum]
    exact tendsto_finsetSum _ fun b _ ↦ (hK t t.isLt.le i b).const_mul _
  have hq1 : ∀ m t, ∑ i, q m t i = 1 := by
    intro m t
    have h := ml_sum Finset.univ (fun _ ↦ 1) (fun i b ↦ PM A (φ m) i t.isLt.le b) fun _ ↦ ν
    simp only [one_mul, sum_PM (hφ m)] at h
    exact h.symm.trans (ml_const_prob 1 fun _ ↦ hνp)
  have key : ∀ m, ∑ t : Fin T, (pV d V J - ∑ i, q m t i * pV d V i) ≤ R / ℓ.delta := by
    intro m
    have h1 := regret_avg hR (isProb_bind (hφ m) hνp) J
    have h2 : ∀ j, avg (bind (rho (φ m)) ν) (ls ℓ j) = Lo ℓ (φ m) false -
        (Lo ℓ (φ m) false - Lo ℓ (φ m) true) * pV d V j := by
      intro j
      rw [avg_bind]
      simp only [avg_rho ℓ (hφ m)]
      rw [hν, sum_rl_mul]
      ring
    have h3 : ∀ (t : Fin T) i, ml t (A.p i t.isLt.le) (fun _ ↦ bind (rho (φ m)) ν) = q m t i :=
      fun t i ↦ ml_bind _ _ _
    simp only [h2, h3] at h1
    set D := Lo ℓ (φ m) false - Lo ℓ (φ m) true with hD
    have hDδ : ℓ.delta ≤ D := delta_le hℓ (hφ m)
    have h4 : ∀ t : Fin T, ∑ i, q m t i * (Lo ℓ (φ m) false - D * pV d V i) -
        (Lo ℓ (φ m) false - D * pV d V J) = D * (pV d V J - ∑ i, q m t i * pV d V i) := by
      intro t
      have h5 : ∑ i, q m t i * (Lo ℓ (φ m) false - D * pV d V i) =
          (∑ i, q m t i) * Lo ℓ (φ m) false - D * ∑ i, q m t i * pV d V i := by
        rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h5, hq1]; ring
    simp only [h4] at h1
    rw [← Finset.mul_sum] at h1
    rw [le_div_iff₀ hδ]
    by_cases h0 : 0 ≤ ∑ t : Fin T, (pV d V J - ∑ i, q m t i * pV d V i)
    · calc _ ≤ (∑ t : Fin T, (pV d V J - ∑ i, q m t i * pV d V i)) * D :=
            mul_le_mul_of_nonneg_left hDδ h0
        _ ≤ R := by rwa [mul_comm]
    · exact (mul_nonpos_of_nonpos_of_nonneg (not_le.1 h0).le hδ.le).trans hR0
  have hlim : Tendsto (fun m ↦ ∑ t : Fin T, (pV d V J - ∑ i, q m t i * pV d V i)) atTop
      (nhds (∑ t : Fin T, (pV d V J - ∑ i, Pr K t d c i V S * pV d V i))) :=
    tendsto_finsetSum _ fun t _ ↦ tendsto_const_nhds.sub
      (tendsto_finsetSum _ fun i _ ↦ (hq t i).mul_const _)
  refine (le_of_eq ?_).trans (le_of_tendsto' hlim key)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h1 := sum_Pr (K := K) hN t.isLt.le hd hc hdc V S
  have h2 : ∑ i, Pr K t d c i V S * pV d V i =
      (1 / 2 + d * mean N) * ∑ i, Pr K t d c i V S +
        d * ∑ i, (ka N (V i) - mean N) * Pr K t d c i V S := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [pV]; ring
  rw [h2, h1, pV]
  ring

/-- Averaging over skills and signs. -/
theorem average_le {ℓ : Loss} (hℓ : ℓ.StrictlyProper) {hN : 2 ≤ N} {A : Mechanism N T}
    (hA : A.OnlineICBI) {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ a, regret ℓ hN A a ≤ R)
    {d c : ℝ} (hd : 0 ≤ d) (hc : 0 < c) (hdc : d + c ≤ 1 / 2) :
    d * (T * (1 / 12 - d / c * (1 / Real.log N * Real.sqrt T))) ≤ R / ℓ.delta := by
  obtain ⟨K, φ, hφ, hK⟩ := exists_kernel hA
  have : NeZero N := ⟨by omega⟩
  let G : Fin T → (Fin N → Bool) → (Fin N → I) → ℝ := fun t S V ↦
    ∑ i, (ka N (V i) - mean N) * Pr K t d c i V S
  have hG : ∀ t S, Continuous (G t S) := fun t S ↦ continuous_finsetSum _ fun i _ ↦
    (((continuous_ka hN).comp (continuous_apply i)).sub continuous_const).mul
      (continuous_Pr hN i S)
  have hk : Continuous fun V : Fin N → I ↦ ka N (top V) :=
    (continuousOn_ka hN).comp_continuous continuous_top top_mem
  have h1 : ∀ S V, d * ∑ t : Fin T, (ka N (top V) - mean N - G t S V) ≤ R / ℓ.delta := by
    intro S V
    obtain ⟨J, hJ⟩ := exists_top V
    rw [hJ]
    exact skill_le hℓ hR0 hR hφ hK hd hc.le hdc V S J
  have hi1 : ∀ t S, Integrable fun V : Fin N → I ↦ ka N (top V) - mean N - G t S V :=
    fun t S ↦ integrable_of_continuous ((hk.sub continuous_const).sub (hG t S))
  have h2 : ∀ S, d * ∑ t : Fin T, ((∫ V : Fin N → I, ka N (top V)) - mean N - ∫ V, G t S V) ≤
      R / ℓ.delta := by
    intro S
    have h := integral_mono ((integrable_finsetSum Finset.univ fun t _ ↦ hi1 t S).const_mul d)
      (integrable_const (R / ℓ.delta)) (h1 S)
    rw [integral_const_mul, integral_finsetSum _ fun t _ ↦ hi1 t S] at h
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    refine (le_of_eq ?_).trans h
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hi2 : Integrable fun V : Fin N → I ↦ ka N (top V) - mean N :=
      integrable_of_continuous (hk.sub continuous_const)
    rw [integral_sub hi2 (integrable_of_continuous (hG t S)),
      integral_sub (integrable_of_continuous hk) (integrable_const _)]
    simp
  have h3 := Finset.sum_le_sum fun (S : Fin N → Bool) (_ : S ∈ Finset.univ) ↦ h2 S
  have hpow : (0 : ℝ) < 2 ^ N := by positivity
  rw [← Finset.mul_sum, Finset.sum_comm] at h3
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at h3
  have h4 : ∑ t : Fin T, ∑ S, ∫ V, G t S V ≤
      T * (2 ^ N * (d / c * (1 / Real.log N * Real.sqrt T))) := by
    calc _ ≤ ∑ _t : Fin T, 2 ^ N * (d / c * (1 / Real.log N * Real.sqrt T)) :=
          Finset.sum_le_sum fun t _ ↦ by
            refine (sensitivity hN t.isLt.le hd hc hdc).trans ?_
            have ht : Real.sqrt (t : ℕ) ≤ Real.sqrt T :=
              Real.sqrt_le_sqrt (by exact_mod_cast t.isLt.le)
            have := log_pos' hN
            gcongr
      _ = _ := by simp
  have h5 := mul_le_mul_of_nonneg_left (best hN) (show (0 : ℝ) ≤ T * 2 ^ N by positivity)
  have h6 : 2 ^ N * (d * (T * (1 / 12 - d / c * (1 / Real.log N * Real.sqrt T)))) ≤
      2 ^ N * (R / ℓ.delta) := by
    refine le_trans ?_ h3
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ hd
    linarith
  exact le_of_mul_le_mul_left h6 hpow

/-- The loss difference is positive, and every Online IC-BI mechanism incurs at least
the stated regret against some adversary. -/
theorem lower_bound (ℓ : Loss) (hℓ : ℓ.StrictlyProper) :
    0 < ℓ.delta ∧
      ∀ (N T : ℕ) (hN : 2 ≤ N), 1 ≤ T →
        ∀ M : Mechanism N T, M.OnlineICBI →
          ∃ a : Adversary N T,
            ℓ.delta / 2304 * min (T : ℝ) (Real.sqrt T * Real.log N) ≤
              regret ℓ hN M a := by
  have hδ := delta_pos hℓ
  refine ⟨hδ, fun N T hN hT M hM ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  have hL := log_pos' hN
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 (by linarith)
  have hss : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt (by linarith)
  set m := min (T : ℝ) (Real.sqrt T * Real.log N) with hm
  have hm0 : 0 < m := lt_min (by linarith) (mul_pos hs hL)
  have hm1 : m ≤ T := min_le_left _ _
  have hm2 : m ≤ Real.sqrt T * Real.log N := min_le_right _ _
  -- the size of the differences between the experts
  set d := m / (96 * T) with hd
  have hd0 : 0 < d := div_pos hm0 (by linarith)
  have hd1 : d ≤ 1 / 96 := by
    rw [hd, div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hdT : d * T = m / 96 := by rw [hd]; field_simp
  have h := average_le hℓ hM (R := ℓ.delta / 2304 * m) (by positivity)
    (fun a ↦ (hcon a).le) hd0.le (c := 1 / 2 - d) (by linarith) (by linarith)
  have h1 : d / (1 / 2 - d) * (1 / Real.log N * Real.sqrt T) ≤ 1 / 47 := by
    have h2 : d * Real.sqrt T ≤ Real.log N / 96 := by
      have h3 : (d * Real.sqrt T) * Real.sqrt T ≤ (Real.log N / 96) * Real.sqrt T := by
        rw [mul_assoc, hss, hdT]; linarith
      exact le_of_mul_le_mul_right h3 hs
    have h4 : d / (1 / 2 - d) * (1 / Real.log N * Real.sqrt T) =
        (d * Real.sqrt T) / ((1 / 2 - d) * Real.log N) := by
      have : 1 / 2 - d ≠ 0 := by linarith
      field_simp
    rw [h4, div_le_div_iff₀ (mul_pos (by linarith) hL) (by norm_num)]
    nlinarith
  have h2 : ℓ.delta / 2304 * m / ℓ.delta = m / 2304 := by field_simp
  rw [h2, ← mul_assoc, hdT] at h
  nlinarith

end HonestForecasters
