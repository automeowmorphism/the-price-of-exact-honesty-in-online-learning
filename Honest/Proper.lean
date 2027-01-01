module

public import Mathlib

/-!
# Proper reward rules for a binary outcome
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

/-- Reporting the belief maximizes the expected reward. -/
def Proper (u v : unitInterval → ℝ) : Prop :=
  ∀ b r : unitInterval, (1 - (b : ℝ)) * u r + b * v r ≤ (1 - (b : ℝ)) * u b + b * v b

variable {u u' v : unitInterval → ℝ}

/-- Two proper rules with the same reward at outcome `1`. -/
theorem Proper.abs_sub_le (h : Proper u v) (h' : Proper u' v) {b r : unitInterval}
    (hbr : (b : ℝ) < r) (hr : (r : ℝ) ≤ 7 / 8) :
    0 ≤ v r - v b ∧ |(u b - u' b) - (u r - u' r)| ≤ 64 * (r - b) * (v r - v b) := by
  have h1 := h b r
  have h2 := h r b
  have h1' := h' b r
  have h2' := h' r b
  have hb := b.2.1
  have hr1 : 0 < 1 - (r : ℝ) := by linarith
  have hb1 : 0 < 1 - (b : ℝ) := by linarith
  set y := v r - v b with hy
  have a1 : b * y ≤ (1 - b) * (u b - u r) := by rw [hy]; linarith
  have a2 : (1 - r) * (u b - u r) ≤ r * y := by rw [hy]; linarith
  have a1' : b * y ≤ (1 - b) * (u' b - u' r) := by rw [hy]; linarith
  have a2' : (1 - r) * (u' b - u' r) ≤ r * y := by rw [hy]; linarith
  have hy0 : 0 ≤ y := by
    have e1 := mul_le_mul_of_nonneg_left a1 hr1.le
    have e2 := mul_le_mul_of_nonneg_left a2 hb1.le
    have e3 : 0 ≤ (r - b) * y := by nlinarith
    exact nonneg_of_mul_nonneg_right e3 (by linarith)
  refine ⟨hy0, ?_⟩
  have key : ∀ x x' : ℝ, b * y ≤ (1 - b) * x → (1 - r) * x' ≤ r * y →
      x' - x ≤ 64 * (r - b) * y := by
    intro x x' e1 e2
    have e3 := mul_le_mul_of_nonneg_left e1 hr1.le
    have e4 := mul_le_mul_of_nonneg_left e2 hb1.le
    have e5 : (1 - r) * (1 - b) * (x' - x) ≤ (r - b) * y := by linarith
    have e6 : (1 : ℝ) / 64 ≤ (1 - r) * (1 - b) := by nlinarith
    by_contra hc
    push Not at hc
    have e7 : 0 ≤ (r - b) * y := mul_nonneg (by linarith) hy0
    have e8 : 0 < x' - x := by linarith
    have e9 := mul_le_mul_of_nonneg_right e6 e8.le
    linarith
  have k1 := key _ _ a1 a2'
  have k2 := key _ _ a1' a2
  rw [abs_le]
  constructor <;> linarith

/-- The point of the unit interval closest to `t`. -/
def clip (t : ℝ) : unitInterval := Set.projIcc 0 1 zero_le_one t

theorem clip_val {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (clip t : ℝ) = t := by
  rw [clip, Set.projIcc_of_mem _ ⟨h0, h1⟩]

theorem Proper.sub_eq_of_lt (h : Proper u v) (h' : Proper u' v)
    (hv : ∀ r, v r ∈ Set.Icc (0 : ℝ) 1) {b r : unitInterval}
    (hbr : (b : ℝ) < r) (hr : (r : ℝ) ≤ 7 / 8) : u b - u' b = u r - u' r := by
  have hb := b.2.1
  have key : ∀ n : ℕ, 0 < n → |(u b - u' b) - (u r - u' r)| ≤ 64 / n := by
    intro n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    let p : ℕ → unitInterval := fun j ↦ clip (b + j * ((r - b) / n))
    have hp : ∀ j ≤ n, (p j : ℝ) = b + j * ((r - b) / n) := by
      intro j hj
      have hj' : (j : ℝ) ≤ n := by exact_mod_cast hj
      have h1 : 0 ≤ (j : ℝ) * ((r - b) / n) :=
        mul_nonneg (by positivity) (div_nonneg (by linarith) hn'.le)
      have h2 : (j : ℝ) * ((r - b) / n) ≤ n * ((r - b) / n) :=
        mul_le_mul_of_nonneg_right hj' (div_nonneg (by linarith) hn'.le)
      rw [mul_div_cancel₀ _ hn'.ne'] at h2
      exact clip_val (by linarith) (by linarith)
    have hp0 : p 0 = b := Subtype.ext (by rw [hp 0 (Nat.zero_le _)]; simp)
    have hpn : p n = r := Subtype.ext (by
      rw [hp n le_rfl, mul_div_cancel₀ _ hn'.ne']; ring)
    have step : ∀ j ≤ n, |(u b - u' b) - (u (p j) - u' (p j))| ≤
        64 * ((r - b) / n) * (v (p j) - v b) := by
      intro j
      induction j with
      | zero => intro _; rw [hp0]; simp
      | succ j ih =>
        intro hj
        have e1 := hp j (by omega)
        have e2 := hp (j + 1) hj
        have hd : 0 < ((r : ℝ) - b) / n := div_pos (by linarith) hn'
        have e3 : (p (j + 1) : ℝ) - p j = (r - b) / n := by rw [e1, e2]; push_cast; ring
        have e4 : (p (j + 1) : ℝ) ≤ 7 / 8 := by
          refine le_trans ?_ hr
          have hj' : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
          have := mul_le_mul_of_nonneg_right hj' hd.le
          rw [mul_div_cancel₀ _ hn'.ne'] at this
          rw [e2]; linarith
        have h1 := (h.abs_sub_le h' (b := p j) (r := p (j + 1)) (by linarith) e4).2
        rw [e3] at h1
        have h2 := ih (by omega)
        have := abs_add_le ((u b - u' b) - (u (p j) - u' (p j)))
          ((u (p j) - u' (p j)) - (u (p (j + 1)) - u' (p (j + 1))))
        rw [show (u b - u' b) - (u (p j) - u' (p j)) +
          ((u (p j) - u' (p j)) - (u (p (j + 1)) - u' (p (j + 1)))) =
          (u b - u' b) - (u (p (j + 1)) - u' (p (j + 1))) by ring] at this
        linarith
    have h1 := step n le_rfl
    rw [hpn] at h1
    refine h1.trans ?_
    have h2 : v r - v b ≤ 1 := by linarith [(hv r).2, (hv b).1]
    have h3 := (h.abs_sub_le h' hbr hr).1
    have h4 : 64 * (((r : ℝ) - b) / n) ≤ 64 / n := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) hn'.le
    calc 64 * (((r : ℝ) - b) / n) * (v r - v b) ≤ 64 / n * 1 :=
          mul_le_mul h4 h2 h3 (by positivity)
      _ = _ := mul_one _
  by_contra hne
  have hpos : 0 < |(u b - u' b) - (u r - u' r)| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (64 / |(u b - u' b) - (u r - u' r)|)
  have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hn
  have h1 := key n (by exact_mod_cast hn0)
  rw [div_lt_iff₀ hpos] at hn
  rw [le_div_iff₀ hn0] at h1
  linarith

theorem Proper.sub_eq (h : Proper u v) (h' : Proper u' v)
    (hv : ∀ r, v r ∈ Set.Icc (0 : ℝ) 1) {b r : unitInterval}
    (hb : (b : ℝ) ≤ 7 / 8) (hr : (r : ℝ) ≤ 7 / 8) : u b - u' b = u r - u' r := by
  rcases lt_trichotomy (b : ℝ) r with h1 | h1 | h1
  · exact h.sub_eq_of_lt h' hv h1 hr
  · rw [Subtype.ext h1]
  · exact (h.sub_eq_of_lt h' hv h1 hb).symm

/-! ## Grids -/

/-- The `k`-th point of the grid of step `1 / (8 M)` that starts at `c`. -/
def gp (M : ℕ) (c : ℝ) (k : ℕ) : unitInterval := clip (c + k / (8 * M))

variable {M : ℕ} {c : ℝ}

theorem gp_val (hM : 0 < M) (hc : 0 ≤ c) (hc' : c ≤ 7 / 8) {k : ℕ} (hk : k ≤ M) :
    (gp M c k : ℝ) = c + k / (8 * M) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hk' : (k : ℝ) ≤ M := by exact_mod_cast hk
  have : (k : ℝ) / (8 * M) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  exact clip_val (by positivity) (by linarith)

theorem gp_le (hM : 0 < M) (hc : 0 ≤ c) (hc' : c ≤ 3 / 4) {k : ℕ} (hk : k ≤ M) :
    (gp M c k : ℝ) ≤ 7 / 8 := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hk' : (k : ℝ) ≤ M := by exact_mod_cast hk
  rw [gp_val hM hc (by linarith) hk]
  have : (k : ℝ) / (8 * M) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

/-- The combination of truthful rewards that approximates the average reward at outcome `0`. -/
def lin (M : ℕ) (c : ℝ) (G : unitInterval → ℝ) : ℝ :=
  ∑ k ∈ Finset.range M,
    (G (gp M c k) / M - 8 * (gp M c k * (G (gp M c (k + 1)) - G (gp M c k))))

theorem lin_sum {ι : Type*} (S : Finset ι) (a : ι → ℝ) (G : ι → unitInterval → ℝ) :
    lin M c (fun r ↦ ∑ i ∈ S, a i * G i r) = ∑ i ∈ S, a i * lin M c (G i) := by
  simp only [lin, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

theorem abs_lin_le (hM : 0 < M) (hc : 0 ≤ c) (hc' : c ≤ 7 / 8) {G : unitInterval → ℝ} {e : ℝ}
    (hG : ∀ r, |G r| ≤ e) : |lin M c G| ≤ 17 * e := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have he : 0 ≤ e := (abs_nonneg _).trans (hG 0)
  have h1 : ∀ m ≤ M, |∑ k ∈ Finset.range m, gp M c k * (G (gp M c (k + 1)) - G (gp M c k)) -
      gp M c m * G (gp M c m)| ≤ gp M c m * e := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [Finset.sum_range_zero, zero_sub, abs_neg, abs_mul, abs_of_nonneg (gp M c 0).2.1]
      exact mul_le_mul_of_nonneg_left (hG _) (gp M c 0).2.1
    | succ m ih =>
      intro hm
      have h2 := ih (by omega)
      have h3 : 0 ≤ (gp M c (m + 1) : ℝ) - gp M c m := by
        rw [gp_val hM hc hc' hm, gp_val hM hc hc' (by omega)]
        push_cast
        rw [add_div]
        have : (0 : ℝ) ≤ 1 / (8 * M) := by positivity
        linarith
      rw [Finset.sum_range_succ]
      have e1 : ∑ k ∈ Finset.range m, (gp M c k : ℝ) * (G (gp M c (k + 1)) - G (gp M c k)) +
          gp M c m * (G (gp M c (m + 1)) - G (gp M c m)) - gp M c (m + 1) * G (gp M c (m + 1)) =
          (∑ k ∈ Finset.range m, (gp M c k : ℝ) * (G (gp M c (k + 1)) - G (gp M c k)) -
            gp M c m * G (gp M c m)) +
          -((gp M c (m + 1) - gp M c m) * G (gp M c (m + 1))) := by ring
      rw [e1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_of_nonneg h3]
      have := mul_le_mul_of_nonneg_left (hG (gp M c (m + 1))) h3
      linarith
  have h2 := h1 M le_rfl
  have h3 : |∑ k ∈ Finset.range M, (gp M c k : ℝ) * (G (gp M c (k + 1)) - G (gp M c k))| ≤
      2 * e := by
    have h4 : |(gp M c M : ℝ) * G (gp M c M)| ≤ e := by
      rw [abs_mul, abs_of_nonneg (gp M c M).2.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (gp M c M).2.2).trans (hG _)
    have h5 : (gp M c M : ℝ) * e ≤ e := mul_le_of_le_one_left he (gp M c M).2.2
    have h6 := abs_le.1 h2
    have h7 := abs_le.1 h4
    rw [abs_le]
    constructor <;> linarith [h6.1, h6.2, h7.1, h7.2]
  have h4 : |∑ k ∈ Finset.range M, G (gp M c k) / M| ≤ e := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _k ∈ Finset.range M, e / M := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_div, abs_of_pos hM']
          exact div_le_div_of_nonneg_right (hG _) hM'.le
      _ = e := by simp; field_simp
  rw [lin, Finset.sum_sub_distrib, ← Finset.mul_sum]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 8)]
  linarith

/-- The average reward at outcome `0` over a grid is almost a combination of truthful rewards. -/
theorem Proper.grid (hM : 0 < M) (hc : 0 ≤ c) (hc' : c ≤ 7 / 8) (h : Proper u v)
    (hu : ∀ r, u r ∈ Set.Icc (0 : ℝ) 1) (hv : ∀ r, v r ∈ Set.Icc (0 : ℝ) 1) :
    |∑ k ∈ Finset.range M, u (gp M c k) / M -
      lin M c fun b ↦ (1 - (b : ℝ)) * u b + b * v b| ≤ 2 / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  let g : ℕ → ℝ := fun k ↦ v (gp M c k) - u (gp M c k)
  rw [lin, ← Finset.sum_sub_distrib]
  have key : ∀ k ∈ Finset.range M,
      |u (gp M c k) / M - (((1 - (gp M c k : ℝ)) * u (gp M c k) + gp M c k * v (gp M c k)) / M -
        8 * (gp M c k * (((1 - (gp M c (k + 1) : ℝ)) * u (gp M c (k + 1)) +
          gp M c (k + 1) * v (gp M c (k + 1))) -
          ((1 - (gp M c k : ℝ)) * u (gp M c k) + gp M c k * v (gp M c k)))))| ≤
      (g (k + 1) - g k) / M := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have e1 := gp_val hM hc hc' hk'.le
    have e2 := gp_val hM hc hc' (show k + 1 ≤ M by omega)
    have h1 := h (gp M c (k + 1)) (gp M c k)
    have h2 := h (gp M c k) (gp M c (k + 1))
    have h0 := (gp M c k).2
    have hd : (gp M c (k + 1) : ℝ) = gp M c k + 1 / (8 * M) := by
      rw [e1, e2]; push_cast; ring
    set p : ℝ := (gp M c k : ℝ)
    set u0 := u (gp M c k)
    set v0 := v (gp M c k)
    set u1 := u (gp M c (k + 1))
    set v1 := v (gp M c (k + 1))
    rw [hd] at h1 ⊢
    set d : ℝ := 1 / (8 * M) with hd'
    have hMd : (1 : ℝ) / M = 8 * d := by rw [hd']; field_simp
    set W := ((1 - (p + d)) * u1 + (p + d) * v1) - ((1 - p) * u0 + p * v0) with hW
    have h3 : d * (v0 - u0) ≤ W := by rw [hW]; linarith
    have h4 : W ≤ d * (v1 - u1) := by rw [hW]; linarith
    have e3 : u0 / M - (((1 - p) * u0 + p * v0) / M - 8 * (p * W)) =
        8 * (p * (W - d * (v0 - u0))) := by
      rw [div_eq_mul_one_div, div_eq_mul_one_div ((1 - p) * u0 + p * v0), hMd]; ring
    have e4 : (g (k + 1) - g k) / M = 8 * (d * (v1 - u1) - d * (v0 - u0)) := by
      rw [div_eq_mul_one_div, hMd]; simp only [g]; ring
    rw [e3, e4, abs_of_nonneg (mul_nonneg (by norm_num) (mul_nonneg h0.1 (by linarith)))]
    have := mul_le_of_le_one_left (show 0 ≤ W - d * (v0 - u0) by linarith) h0.2
    linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum key).trans ?_)
  rw [← Finset.sum_div, Finset.sum_range_sub]
  refine div_le_div_of_nonneg_right ?_ hM'.le
  simp only [g]
  linarith [(hu (gp M c M)).1, (hv (gp M c M)).2, (hu (gp M c 0)).2, (hv (gp M c 0)).1]

end HonestForecasters
