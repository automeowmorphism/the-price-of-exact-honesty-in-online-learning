module

public import Honest.Uniform

/-!
# No uniform lower bound of order `√(NT)`
-/

@[expose] public section

noncomputable section

open Filter

namespace HonestForecasters

/-- The power of the logarithm in the upper bound is of smaller order than `√N`. -/
theorem tendsto_bound (C : ℝ) :
    Tendsto (fun x : ℝ ↦ C * Real.log x ^ (3 / 2 : ℝ) / Real.sqrt x) atTop (nhds 0) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (3 / 2 : ℝ)
    (show (0 : ℝ) < 1 / 2 by norm_num)).tendsto_div_nhds_zero
  have h2 := h1.const_mul C
  rw [mul_zero] at h2
  refine h2.congr fun x ↦ ?_
  rw [Real.sqrt_eq_rpow, mul_div_assoc]

/-- No positive constant gives a uniform `√(NT)` lower bound for all sufficiently
large `N` and all `T ≥ T₀(N)`. The choice `T₀(N) = N` is a special case. -/
theorem no_sqrt_NT_lower_bound (T₀ : ℕ → ℕ) (ℓ : Loss) (hℓ : ℓ.StrictlyProper) :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ N in (atTop : Filter ℕ),
        ∀ (hN : 2 ≤ N) (T : ℕ), T₀ N ≤ T →
          ∀ M : Mechanism N T, M.OnlineICBI →
            ∃ a : Adversary N T,
              c * Real.sqrt ((N : ℝ) * (T : ℝ)) ≤ regret ℓ hN M a := by
  rintro ⟨c, hc, h⟩
  obtain ⟨C, hC⟩ := uniform_upper_bound
  have hlim := ((tendsto_bound C).comp tendsto_natCast_atTop_atTop).eventually_lt_const hc
  obtain ⟨N, h1, h2, hN⟩ := (h.and (hlim.and (eventually_ge_atTop 2))).exists
  set T := max 1 (T₀ N) with hT
  obtain ⟨M, hM, hreg⟩ := hC ℓ hℓ N T hN (le_max_left _ _)
  obtain ⟨a, ha⟩ := h1 hN T (le_max_right _ _) M hM
  have h3 := ha.trans (hreg a)
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast (by omega : 0 < N))
  have hsT : 0 < Real.sqrt T :=
    Real.sqrt_pos.2 (by exact_mod_cast (Nat.one_pos.trans_le (le_max_left 1 (T₀ N))))
  simp only [Function.comp_apply] at h2
  rw [div_lt_iff₀ hs] at h2
  rw [Real.sqrt_mul (by positivity)] at h3
  have h4 := mul_lt_mul_of_pos_right h2 hsT
  linarith

end HonestForecasters
