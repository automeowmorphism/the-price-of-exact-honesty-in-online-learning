module

public import Mathlib

/-!
# The identity as a sine series

Near zero the identity is a sine series with quickly decreasing coefficients.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

open Real

/-- The fourth difference of the coefficients of the fifth Bernoulli polynomial. -/
theorem exists_sine_series : ∃ β : ℕ → ℝ, Summable (fun n ↦ |β n| * (1 + n) ^ 2) ∧
    ∀ y : ℝ, |y| ≤ 1 / 10 → HasSum (fun n ↦ β n * sin (2 * π * n * y)) y := by
  let P : ℝ → ℝ := fun x ↦ (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 5)).eval x
  let c : ℝ := (-1) ^ (2 + 1) * (2 * π) ^ (2 * 2 + 1) / 2 / (2 * 2 + 1).factorial
  have hP : ∀ x, P x = x ^ 5 - 5 / 2 * x ^ 4 + 5 / 3 * x ^ 3 - 1 / 6 * x +
      ((_root_.bernoulli 5 : ℚ) : ℝ) := by
    intro x
    have h4 : _root_.bernoulli 4 = -1 / 30 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_four]; norm_num
    have h3 : _root_.bernoulli 3 = 0 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_three]
    have h2 : _root_.bernoulli 2 = 1 / 6 := by
      rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_two]; norm_num
    simp only [P, Polynomial.bernoulli, Finset.sum_range_succ, Finset.sum_range_zero, h4, h3, h2,
      bernoulli_zero, bernoulli_one]
    simp [Nat.choose]
    ring
  have hc : c ≠ 0 := by
    have : (2 * π) ^ (2 * 2 + 1) ≠ 0 := by positivity
    simp only [c]
    refine div_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) this) two_ne_zero) ?_
    positivity
  have hs : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ 5 * sin (2 * π * n * x)) (c * P x) := fun x hx ↦
    hasSum_one_div_nat_pow_mul_sin (k := 2) (by norm_num) hx
  let w : ℕ → ℝ := fun n ↦ 6 - 8 * cos (2 * π * n * (1 / 10)) + 2 * cos (2 * π * n * (1 / 5))
  have hw : ∀ n, |w n| ≤ 16 := fun n ↦ by
    have h1 := abs_le.1 (abs_cos_le_one (2 * π * n * (1 / 10)))
    have h2 := abs_le.1 (abs_cos_le_one (2 * π * n * (1 / 5)))
    exact abs_le.2 ⟨by simp only [w]; linarith [h1.2, h2.1], by simp only [w]; linarith [h1.1, h2.2]⟩
  refine ⟨fun n ↦ 250 / 3 / c * (1 / (n : ℝ) ^ 5 * ((-1) ^ n * w n)), ?_, fun y hy ↦ ?_⟩
  · have h1 : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ 3 := by
      exact Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3)
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      (h1.mul_left (|250 / 3 / c| * (16 * 4)))
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : |(-1 : ℝ) ^ n * w n| ≤ 16 := by rw [abs_mul]; simpa using hw n
      rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 / (n : ℝ) ^ 5 by positivity)]
      have h3 : (1 + (n : ℝ)) ^ 2 ≤ 4 * n ^ 2 := by nlinarith
      calc |250 / 3 / c| * (1 / (n : ℝ) ^ 5 * |(-1 : ℝ) ^ n * w n|) * (1 + (n : ℝ)) ^ 2
          ≤ |250 / 3 / c| * (1 / (n : ℝ) ^ 5 * 16) * (4 * n ^ 2) := by gcongr
        _ = _ := by field_simp
  · have hy' := abs_le.1 hy
    have h := ((((hs (1 / 2 + y + 1 / 5) ⟨by linarith, by linarith⟩).sub
      ((hs (1 / 2 + y + 1 / 10) ⟨by linarith, by linarith⟩).mul_left 4)).add
      ((hs (1 / 2 + y) ⟨by linarith, by linarith⟩).mul_left 6)).sub
      ((hs (1 / 2 + y - 1 / 10) ⟨by linarith, by linarith⟩).mul_left 4)).add
      (hs (1 / 2 + y - 1 / 5) ⟨by linarith, by linarith⟩)
    have h2 := h.mul_left (250 / 3 / c)
    have e : 250 / 3 / c * (c * P (1 / 2 + y + 1 / 5) - 4 * (c * P (1 / 2 + y + 1 / 10)) +
        6 * (c * P (1 / 2 + y)) - 4 * (c * P (1 / 2 + y - 1 / 10)) +
        c * P (1 / 2 + y - 1 / 5)) = y := by
      simp only [hP]; field_simp; ring
    rw [e] at h2
    refine h2.congr_fun fun n ↦ ?_
    have hπ : ∀ d : ℝ, sin (2 * π * n * (1 / 2 + y + d)) =
        (-1) ^ n * (sin (2 * π * n * y) * cos (2 * π * n * d) +
          cos (2 * π * n * y) * sin (2 * π * n * d)) := by
      intro d
      rw [show 2 * π * n * (1 / 2 + y + d) = (2 * π * n * y + 2 * π * n * d) + n * π by ring,
        sin_add_nat_mul_pi, sin_add]
    have h5 := hπ (1 / 5)
    have h10 := hπ (1 / 10)
    have h0 := hπ 0
    have h10' := hπ (-(1 / 10))
    have h5' := hπ (-(1 / 5))
    simp only [mul_neg, mul_zero, cos_neg, sin_neg, cos_zero, sin_zero, add_zero, mul_one] at h0 h10' h5'
    simp only [sub_eq_add_neg, h5, h10, h0, h10', h5', w]
    ring

/-- The coefficients of the sine series of the identity. -/
def sineB : ℕ → ℝ := Classical.choose exists_sine_series

/-- The weighted sum of the coefficients. -/
def sineC : ℝ := ∑' n, |sineB n| * (1 + n) ^ 2

theorem sum_sineB_le (R : ℕ) : ∑ n ∈ Finset.range R, |sineB n| * (1 + n) ^ 2 ≤ sineC :=
  (Classical.choose_spec exists_sine_series).1.sum_le_tsum _ fun _ _ ↦ by positivity

theorem sineC_nonneg : 0 ≤ sineC := tsum_nonneg fun _ ↦ by positivity

/-- Finitely many terms suffice for every accuracy. -/
theorem exists_sine_approx {δ : ℝ} (hδ : 0 < δ) : ∃ R : ℕ, ∀ y : ℝ, |y| ≤ 1 / 10 →
    |∑ n ∈ Finset.range R, sineB n * sin (2 * π * n * y) - y| ≤ δ := by
  have h1 : Summable fun n ↦ |sineB n| := by
    refine Summable.of_nonneg_of_le (fun n ↦ abs_nonneg _) (fun n ↦ ?_)
      (Classical.choose_spec exists_sine_series).1
    exact le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ (by
      have : (0 : ℝ) ≤ n := by positivity
      linarith))
  obtain ⟨R, hR⟩ := ((tendsto_sum_nat_add fun n ↦ |sineB n|).eventually
    (ge_mem_nhds hδ)).exists
  refine ⟨R, fun y hy ↦ ?_⟩
  have h2 := (Classical.choose_spec exists_sine_series).2 y hy
  have h3 := h2.summable.sum_add_tsum_nat_add R
  rw [h2.tsum_eq] at h3
  have h4 : ∀ n, ‖sineB n * sin (2 * π * n * y)‖ ≤ |sineB n| := fun n ↦ by
    rw [norm_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  have h5 : ‖∑' n, sineB (n + R) * sin (2 * π * (n + R : ℕ) * y)‖ ≤ ∑' n, |sineB (n + R)| :=
    tsum_of_norm_bounded ((summable_nat_add_iff R).2 h1).hasSum fun n ↦ h4 _
  rw [abs_sub_comm]
  refine le_trans (le_of_eq ?_) (h5.trans hR)
  rw [Real.norm_eq_abs]
  congr 1
  exact sub_eq_of_eq_add' h3.symm

end HonestForecasters
