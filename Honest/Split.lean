module

public import Honest.Waves

/-!
# Splitting the error into waves

A finite family of frequencies, which does not depend on the losses, controls the error of every
sequence of losses.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

open scoped ContDiff

variable {N : ℕ}

/-- A coordinate with the number of a wave. -/
abbrev Letter (N R : ℕ) := Fin N × (Fin R × Bool)

/-- The number of the wave of a letter. -/
def Letter.num {R : ℕ} (p : Letter N R) : ℕ × Bool := (p.2.1, p.2.2)

/-- The frequency of a word. -/
def frq (r : ℝ) (i : Fin N) {R m : ℕ} (ζ : Fin m → Letter N R) : Fin N → ℝ :=
  ∑ a, nw r (ζ a).num • (bv (ζ a).1 1 - bv i 1)

/-- The coordinates of a word. -/
def crd {R m : ℕ} (ζ : Fin m → Letter N R) : List (Fin N) := List.ofFn fun a ↦ (ζ a).1

/-- The size of the coefficient of a word. -/
def msz (θ r : ℝ) {R m : ℕ} (ζ : Fin m → Letter N R) : ℝ :=
  (m + 1) * ∏ a, (8 * θ * ‖cw r (ζ a).num‖)

theorem length_crd {R m : ℕ} (ζ : Fin m → Letter N R) : (crd ζ).length = m := by simp [crd]

theorem frq_eq_zero {r : ℝ} {i : Fin N} {R m : ℕ} (ζ : Fin m → Letter N R) (a : Fin N) (hi : a ≠ i)
    (ha : a ∉ crd ζ) : frq r i ζ a = 0 := by
  rw [frq, Finset.sum_apply]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  have h1 : a ≠ (ζ b).1 := fun h ↦ ha (by rw [crd, List.mem_ofFn]; exact ⟨b, h.symm⟩)
  simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne hi]

theorem sum_abs_bv (i : Fin N) : ∑ a, |(bv i 1 : Fin N → ℝ) a| = 1 := by
  rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [Pi.single_eq_of_ne hb]) (by simp)]
  simp

theorem frq_le {r : ℝ} (hr : 0 < r) (i : Fin N) {R m : ℕ} (ζ : Fin m → Letter N R) :
    1 + r * ∑ a, |frq r i ζ a| ≤ ∏ a, (1 + ((ζ a).num.1 : ℝ)) := by
  have h1 : ∑ a, |frq r i ζ a| ≤ ∑ b, 2 * |nw r (ζ b).num| := by
    calc ∑ a, |frq r i ζ a| ≤ ∑ a, ∑ b, |nw r (ζ b).num| *
          (|(bv (ζ b).1 1 : Fin N → ℝ) a| + |(bv i 1 : Fin N → ℝ) a|) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [frq, Finset.sum_apply]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
          rw [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_sub _ _) (abs_nonneg _)
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_abs_bv, sum_abs_bv]; ring
  have h2 : r * ∑ a, |frq r i ζ a| ≤ ∑ b, ((ζ b).num.1 : ℝ) := by
    refine (mul_le_mul_of_nonneg_left h1 hr.le).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ ↦ abs_nw_le hr _
  have h3 : ∀ s : Finset (Fin m), 1 + ∑ b ∈ s, ((ζ b).num.1 : ℝ) ≤
      ∏ b ∈ s, (1 + ((ζ b).num.1 : ℝ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert b s hb ih =>
      rw [Finset.sum_insert hb, Finset.prod_insert hb]
      have h4 : 0 ≤ ∑ b ∈ s, ((ζ b).num.1 : ℝ) := Finset.sum_nonneg fun _ _ ↦ by positivity
      have h5 : (0 : ℝ) ≤ (ζ b).num.1 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 1 + ((ζ b).num.1 : ℝ)),
        mul_nonneg h5 h4]
  linarith [h3 Finset.univ]

theorem msz_nonneg {θ : ℝ} (hθ : 0 ≤ θ) (r : ℝ) {R m : ℕ} (ζ : Fin m → Letter N R) :
    0 ≤ msz θ r ζ :=
  mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)

/-- The sizes have a bounded sum, also with quadratic weights in the frequencies. -/
theorem sum_msz_le {θ r : ℝ} (hθ : 0 ≤ θ) (hr : 0 < r) (hs : 320 * (θ * r) * N * sineC ≤ 1 / 2)
    (i : Fin N) (R M : ℕ) : ∑ m ∈ Finset.range M, ∑ ζ : Fin m → Letter N R,
      msz θ r ζ * (1 + r * ∑ a, |frq r i ζ a|) ^ 2 ≤ 4 := by
  set κ : Letter N R → ℝ := fun p ↦ 8 * θ * ‖cw r p.num‖ * (1 + (p.num.1 : ℝ)) ^ 2 with hκ
  have hb : ∑ p, κ p ≤ 1 / 2 := by
    refine le_trans ?_ hs
    have h1 : ∑ p, κ p = 320 * (θ * r) * N * ∑ n ∈ Finset.range R, |sineB n| * (1 + n) ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_range]
      simp only [hκ, Letter.num, norm_cw hr]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Fintype.sum_bool]; ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left (sum_sineB_le R) (by positivity)
  have hb0 : 0 ≤ ∑ p, κ p := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine le_trans (Finset.sum_le_sum fun m _ ↦ ?_) (sum_succ_mul_pow_le hb0 hb M)
  rw [← sum_prod_words, Finset.mul_sum]
  refine Finset.sum_le_sum fun ζ _ ↦ ?_
  have h1 := frq_le hr i ζ
  have h2 : 0 ≤ 1 + r * ∑ a, |frq r i ζ a| := by
    have : 0 ≤ ∑ a, |frq r i ζ a| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    positivity
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h2 h1 2) (msz_nonneg hθ r ζ)).trans
    (le_of_eq ?_)
  rw [msz, ← Finset.prod_pow, mul_assoc, ← Finset.prod_mul_distrib]

section
variable [NeZero N] {θ r σ : ℝ} {T k : ℕ} {i j : Fin N} {x : ℕ → Fin N → ℝ}

/-- The approximation of the distances to the followed point. -/
def tap (r : ℝ) (R : ℕ) (t : Fin N → ℝ) (h : Fin N) : ℝ :=
  40 * r * ∑ n ∈ Finset.range R, sineB n * Real.sin (2 * Real.pi * n * (t h / (40 * r)))

omit [NeZero N] in
/-- The terms of Taylor's formula are sums of waves. -/
theorem Dt_tap (f : (Fin N → ℝ) → ℝ) (r : ℝ) (R m : ℕ) {i : Fin N} {t c X : Fin N → ℝ}
    (ht : ∀ h, t h = X h - X i - c h) (hc : c i = 0) :
    ((Dt m (tap r R t) f c : ℝ) : ℂ) = ∑ ζ : Fin m → Letter N R, (∏ a, cw r (ζ a).num) *
      (Dw (crd ζ) f c * rot (frq r i ζ) c * (rot (frq r i ζ) X)⁻¹) := by
  have h1 := sum_words_prod (Λ := Fin R × Bool) (m := m)
    (fun h p ↦ cw r (p.1, p.2) * Complex.exp ((nw r (p.1, p.2) * t h : ℝ) * Complex.I))
    (fun w ↦ (Dw (List.ofFn w) f c : ℂ))
  have h2 : ((Dt m (tap r R t) f c : ℝ) : ℂ) = ∑ w : Fin m → Fin N, (∏ a, ∑ p : Fin R × Bool,
      cw r (p.1, p.2) * Complex.exp ((nw r (p.1, p.2) * t (w a) : ℝ) * Complex.I)) *
        (Dw (List.ofFn w) f c : ℂ) := by
    rw [Dt, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Complex.ofReal_mul, Complex.ofReal_prod]
    simp only [tap, sum_waves]
  rw [h2, h1]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  rw [Finset.prod_mul_distrib, mul_assoc]
  congr 1
  rw [mul_comm, mul_assoc]
  congr 1
  rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, rot, rot, ← Complex.exp_neg,
    ← Complex.exp_add, ← neg_mul, ← add_mul, ← Complex.ofReal_neg, ← Complex.ofReal_add]
  congr 3
  have h3 : ∀ v : Fin N → ℝ, ∑ h, frq r i ζ h * v h =
      ∑ a, nw r (Letter.num (ζ a)) * (v (ζ a).1 - v i) := by
    intro v
    simp only [frq, Finset.sum_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, sub_mul,
      Finset.sum_sub_distrib]
    simp [Pi.single_apply]
  rw [h3, h3, hc, neg_neg, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ht, Letter.num]; ring

variable (hp : PathSmall N T r θ) (h : Tiny θ (16 * θ) T (k + 1) σ) (hij : i ≠ j)
include hp h hij

/-- The error field at the cumulative losses is close to a sum of waves. -/
theorem abs_efld_sub_le {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1 / 10) {R : ℕ}
    (hR : ∀ y : ℝ, |y| ≤ 1 / 10 →
      |∑ n ∈ Finset.range R, sineB n * Real.sin (2 * Real.pi * n * y) - y| ≤ δ) (M : ℕ)
    (hx : ∀ s, ∀ m, x s m ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (hn : n ≤ T) :
    ‖(efld θ k i j x n (cum x n) : ℂ) - ∑ m ∈ Finset.range M, ∑ ζ : Fin m → Letter N R,
      (∏ a, cw r (ζ a).num) / m.factorial * (wcf θ r k i j x (crd ζ) (frq r i ζ) n *
        (rot (frq r i ζ) (cum x n))⁻¹)‖ ≤ eps N k σ * (δ + (1 / 2) ^ M) := by
  have hr := hp.rad
  have hθ := hp.theta
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hNr : θ * r * N ≤ 1 / 10240 := by
    refine le_trans ?_ hp.prod
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  set ε := eps N k σ with hε'
  have hε : 0 ≤ ε := eps_nonneg h.sigma_nonneg
  set e := efld θ k i j x n with he
  have hes : ContDiff ℝ ∞ e := contDiff_efld θ k i j x n
  set c := fpt r i x n with hc
  set t : Fin N → ℝ := fun a ↦ cum x n a - cum x n i - c a with ht
  have ht4 : ∀ a, |t a| ≤ 4 * r := fun a ↦ by
    rw [abs_sub_comm]; exact abs_fpt_sub_le hr i x n a
  have hci : c i = 0 := by simp only [hc, fpt, fol_self]
  have hd : ∀ a, |tap r R t a - t a| ≤ 40 * r * δ := fun a ↦ by
    have h1 := hR (t a / (40 * r)) (by
      rw [abs_div, abs_of_pos (by positivity : 0 < 40 * r), div_le_iff₀ (by positivity)]
      linarith [ht4 a])
    have e1 : tap r R t a - t a = 40 * r * (∑ n ∈ Finset.range R, sineB n *
        Real.sin (2 * Real.pi * n * (t a / (40 * r))) - t a / (40 * r)) := by
      rw [tap, mul_sub]; congr 1; field_simp
    rw [e1, abs_mul, abs_of_pos (by positivity : 0 < 40 * r)]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hbd : ∀ w z, |Dw w e z| ≤ ε * ((8 * θ) ^ w.length * w.length.factorial) := fun w z ↦
    (abs_Dw_efld_le h hij hx hn w hij.symm (.inl rfl) z).trans
      (mul_le_of_le_one_right (by positivity) (om_le_one _ _ _ _))
  have e0 : e (cum x n) = e (c + t) := by
    rw [he, ← efld_add_const θ k i j x n (c + t) (cum x n i)]
    congr 1; funext a; simp [ht]
  have h1 : |e (c + t) - e (c + tap r R t)| ≤ ε * δ := by
    obtain ⟨s, -, hs⟩ := exists_line (hes.differentiable (by simp)) (t - tap r R t) (c + tap r R t)
      zero_lt_one
    rw [one_smul, one_mul, add_assoc, add_sub_cancel] at hs
    rw [hs, D_eq_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h2 : ∀ a ∈ (Finset.univ : Finset (Fin N)), |(t - tap r R t) a * D (bv a 1) e
        (c + tap r R t + s • (t - tap r R t))| ≤ 40 * r * δ * (ε * (8 * θ)) := fun a _ ↦ by
      rw [abs_mul]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
      · rw [Pi.sub_apply, abs_sub_comm]; exact hd a
      · have := hbd [a] (c + tap r R t + s • (t - tap r R t))
        simpa [Dw] using this
    refine (Finset.sum_le_sum h2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 : 0 ≤ ε * δ := by positivity
    calc _ = 320 * (θ * r * N) * (ε * δ) := by ring
      _ ≤ 1 * (ε * δ) := mul_le_mul_of_nonneg_right (by linarith) h3
      _ = _ := one_mul _
  have hτ : ∀ a, |tap r R t a| ≤ 8 * r := fun a ↦ by
    have h2 := abs_add_le (tap r R t a - t a) (t a)
    rw [sub_add_cancel] at h2
    have h3 : 40 * r * δ ≤ 40 * r * (1 / 10) := mul_le_mul_of_nonneg_left hδ1 (by positivity)
    linarith [hd a, ht4 a]
  have h2 := taylor_words hes M c (tap r R t) (K := (N * (8 * r)) ^ M *
    (ε * ((8 * θ) ^ M * M.factorial))) fun s _ ↦ abs_Dt_le hτ fun w ↦ by
      simpa using hbd (List.ofFn w) (c + s • tap r R t)
  have h3 : (N * (8 * r)) ^ M * (ε * ((8 * θ) ^ M * M.factorial)) / M.factorial ≤
      ε * (1 / 2) ^ M := by
    have hf : (M.factorial : ℝ) ≠ 0 := by positivity
    calc _ = ε * (64 * (θ * r * N)) ^ M := by
          rw [show 64 * (θ * r * N) = N * (8 * r) * (8 * θ) by ring, mul_pow _ (8 * θ)]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) M) hε
  have e3 : ∑ m ∈ Finset.range M, ∑ ζ : Fin m → Letter N R,
      (∏ a, cw r (ζ a).num) / m.factorial * (wcf θ r k i j x (crd ζ) (frq r i ζ) n *
        (rot (frq r i ζ) (cum x n))⁻¹) =
      ((∑ m ∈ Finset.range M, Dt m (tap r R t) e c / m.factorial : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Complex.ofReal_div, Dt_tap e r R m (fun a ↦ rfl) hci, Finset.sum_div]
    refine Finset.sum_congr rfl fun ζ _ ↦ ?_
    rw [wcf, Complex.ofReal_natCast]; ring
  rw [e3, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, e0]
  refine (abs_sub_le _ (e (c + tap r R t)) _).trans ?_
  rw [mul_add]
  exact add_le_add h1 (h2.trans h3)

/-- Finitely many frequencies control the error for all losses. -/
theorem exists_waves (hs : 320 * (θ * r) * N * sineC ≤ 1 / 2) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Z : Type) (_ : Fintype Z) (ξ : Z → Fin N → ℝ) (μ : Z → ℝ), (∀ z, 0 ≤ μ z) ∧
      ∑ z, μ z * (1 + r * ∑ a, |ξ z a|) ^ 2 ≤ 4 ∧
      ∀ x : ℕ → Fin N → ℝ, (∀ s, ∀ m, x s m ∈ Set.Icc (0 : ℝ) 1) →
        |∑ n ∈ Finset.range T, efld θ k i j x n (cum x n) * (x n i - x n j)| ≤
          T * δ + eps N k σ * (3 * ∑ z, μ z * pathA T r θ (ξ z) i j x + 64 * r +
            48 * pathK T r θ x) := by
  have hr := hp.rad
  have hθ := hp.theta
  set ε := eps N k σ with hε'
  have hε : 0 ≤ ε := eps_nonneg h.sigma_nonneg
  set δ' := min (1 / 10) (δ / (2 * (ε + 1))) with hδ'
  have hδ0 : 0 < δ' := lt_min (by norm_num) (by positivity)
  obtain ⟨R, hR⟩ := exists_sine_approx hδ0
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδ0 (show (1 / 2 : ℝ) < 1 by norm_num)
  refine ⟨Σ m : Fin M, Fin m → Letter N R, inferInstance, fun z ↦ frq r i z.2, fun z ↦ msz θ r z.2,
    fun z ↦ msz_nonneg hθ.le r z.2, ?_, fun x hx ↦ ?_⟩
  · rw [Fintype.sum_sigma]
    have := sum_msz_le hθ.le hr hs i R M
    rwa [Finset.sum_range] at this
  set μ : (Σ m : Fin M, Fin m → Letter N R) → ℝ := fun z ↦ msz θ r z.2 with hμ
  set ξ : (Σ m : Fin M, Fin m → Letter N R) → Fin N → ℝ := fun z ↦ frq r i z.2 with hξ
  have hμ0 : ∀ z, 0 ≤ μ z := fun z ↦ msz_nonneg hθ.le r z.2
  have hμ4 : ∑ z, μ z * (1 + r * ∑ a, |ξ z a|) ^ 2 ≤ 4 := by
    rw [Fintype.sum_sigma]
    have := sum_msz_le hθ.le hr hs i R M
    rwa [Finset.sum_range] at this
  set w : (Σ m : Fin M, Fin m → Letter N R) → ℕ → ℂ := fun z n ↦
    (∏ a, cw r (z.2 a).num) / (z.1 : ℕ).factorial * (wcf θ r k i j x (crd z.2) (ξ z) n *
        (rot (ξ z) (cum x n))⁻¹) with hw
  have h1 : ∀ n ∈ Finset.range T, ‖((efld θ k i j x n (cum x n) : ℂ) - ∑ z, w z n) *
      ((x n i - x n j : ℝ) : ℂ)‖ ≤ δ := by
    intro n hn
    have h2 := abs_efld_sub_le hp h hij hδ0.le (min_le_left _ _) hR M hx (Finset.mem_range.1 hn).le
    rw [Finset.sum_range, ← Fintype.sum_sigma (fun z : (Σ m : Fin M, Fin m → Letter N R) ↦
      w z n)] at h2
    have h3 : |x n i - x n j| ≤ 1 := by
      have h1 := hx n i; have h2 := hx n j
      exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h4 : ε * (δ' + (1 / 2) ^ M) ≤ δ := by
      have h5 : δ' ≤ δ / (2 * (ε + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at h5
      have h6 := mul_le_mul_of_nonneg_left (add_le_add_right hM.le δ') hε
      nlinarith
    exact (mul_le_of_le_one_right (norm_nonneg _) h3).trans (h2.trans h4)
  have h2 : ∀ z, ‖∑ n ∈ Finset.range T, w z n * ((x n i - x n j : ℝ) : ℂ)‖ ≤
      ε * (μ z * (3 * pathA T r θ (ξ z) i j x + 16 * r +
        12 * (1 + r * ∑ a, |ξ z a|) * pathK T r θ x)) := by
    intro z
    have h3 := norm_sum_wave_le hp h hij hx (crd z.2) (ξ z) (frq_eq_zero z.2)
    have e1 : ∑ n ∈ Finset.range T, w z n * ((x n i - x n j : ℝ) : ℂ) =
        (∏ a, cw r (z.2 a).num) / (z.1 : ℕ).factorial * ∑ n ∈ Finset.range T,
          wcf θ r k i j x (crd z.2) (ξ z) n * ((rot (ξ z) (cum x n))⁻¹ *
            ((x n i - x n j : ℝ) : ℂ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by
        simp only [hw]; ring
    rw [e1, norm_mul]
    refine (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans (le_of_eq ?_)
    have hf : ((z.1 : ℕ).factorial : ℝ) ≠ 0 := by positivity
    rw [norm_div, norm_prod, Complex.norm_natCast, length_crd, Nat.factorial_succ]
    simp only [hμ, msz]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    rw [hε']
    field_simp
  have hPK : 0 ≤ pathK T r θ x :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pathA_nonneg _ _ _
  have h3 : ∑ z, μ z * (3 * pathA T r θ (ξ z) i j x + 16 * r +
        12 * (1 + r * ∑ a, |ξ z a|) * pathK T r θ x) ≤
      3 * ∑ z, μ z * pathA T r θ (ξ z) i j x + 64 * r + 48 * pathK T r θ x := by
    have h4 : ∀ z, μ z * (3 * pathA T r θ (ξ z) i j x + 16 * r +
        12 * (1 + r * ∑ a, |ξ z a|) * pathK T r θ x) ≤ 3 * (μ z * pathA T r θ (ξ z) i j x) +
          μ z * (1 + r * ∑ a, |ξ z a|) ^ 2 * (16 * r + 12 * pathK T r θ x) := by
      intro z
      have h5 : 0 ≤ r * ∑ a, |ξ z a| := mul_nonneg hr.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      set u := r * ∑ a, |ξ z a|
      have h6 : 1 ≤ (1 + u) ^ 2 := one_le_pow₀ (by linarith)
      have h7 : 1 + u ≤ (1 + u) ^ 2 := by nlinarith
      have h8 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ 16 * r by positivity)
      have h9 := mul_le_mul_of_nonneg_right h7 (show 0 ≤ 12 * pathK T r θ x by positivity)
      have h10 := mul_le_mul_of_nonneg_left (add_le_add h8 h9) (hμ0 z)
      linarith
    refine (Finset.sum_le_sum fun z _ ↦ h4 z).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have := mul_le_mul_of_nonneg_right hμ4 (show 0 ≤ 16 * r + 12 * pathK T r θ x by positivity)
    linarith
  have e1 : ((∑ n ∈ Finset.range T, efld θ k i j x n (cum x n) * (x n i - x n j) : ℝ) : ℂ) =
      ∑ n ∈ Finset.range T, ((efld θ k i j x n (cum x n) : ℂ) - ∑ z, w z n) *
        ((x n i - x n j : ℝ) : ℂ) +
      ∑ z, ∑ n ∈ Finset.range T, w z n * ((x n i - x n j : ℝ) : ℂ) := by
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_mul, Complex.ofReal_mul]; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, e1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le_of_le _ h1).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · refine (norm_sum_le_of_le _ fun z _ ↦ h2 z).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left h3 hε

end

end HonestForecasters
