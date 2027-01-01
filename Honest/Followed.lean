module

public import Honest.Estimate
public import Honest.Slope

/-!
# Weights along followed differences

The weights use differences of cumulative losses that are followed with a slack. They are close to
exponential weights, and they change only when a followed difference moves.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N T : ℕ}

/-- The cumulative losses of the first `n` rounds. -/
def cum (y : ℕ → Fin N → ℝ) (n : ℕ) : Fin N → ℝ := ∑ s ∈ Finset.range n, y s

theorem cum_succ (y : ℕ → Fin N → ℝ) (n : ℕ) : cum y (n + 1) = cum y n + y n :=
  Finset.sum_range_succ _ _

/-- The difference of the cumulative losses of `m` and `h`, followed with slack `R`. -/
def fol (R : ℝ) (m h : Fin N) (y : ℕ → Fin N → ℝ) (n : ℕ) : ℝ :=
  cum y n m - cum y n h - (walk R 0 m h y n).re

variable {R θ : ℝ} (m h i j : Fin N) (y : ℕ → Fin N → ℝ) (n : ℕ)

theorem walk_self (ξ : Fin N → ℝ) : walk R ξ m m y n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk, ih]; simp [clamp]

theorem fol_self : fol R m m y n = 0 := by simp [fol, walk_self m y n 0]

theorem abs_fol_sub_le (hR : 0 < R) : |fol R m h y n - (cum y n m - cum y n h)| ≤ R := by
  rw [fol, sub_sub_cancel_left, abs_neg]
  exact (Complex.abs_re_le_norm _).trans (norm_walk_le 0 m h y n hR)

theorem abs_fol_succ_le : |fol R m h y (n + 1) - fol R m h y n| ≤ cut R 0 m h y n := by
  have e : fol R m h y (n + 1) - fol R m h y n =
      (walk R 0 m h y n + ((y n m - y n h : ℝ) : ℂ) -
        clamp R (walk R 0 m h y n + ((y n m - y n h : ℝ) : ℂ))).re := by
    simp only [fol, cum_succ, walk, zero_rot, one_mul, Pi.add_apply, Complex.sub_re, Complex.add_re,
      Complex.ofReal_re]
    ring
  rw [e]; exact Complex.abs_re_le_norm _

/-- The weight of expert `m`. -/
def fw (R θ : ℝ) (m : Fin N) (y : ℕ → Fin N → ℝ) (n : ℕ) : ℝ :=
  (∑ h, Real.exp (θ * fol R m h y n))⁻¹

/-- The weight of a pair. -/
def fv (R θ : ℝ) (i j : Fin N) (y : ℕ → Fin N → ℝ) (n : ℕ) : ℝ := fw R θ i y n * fw R θ j y n

theorem fw_past : Past n fun y ↦ fw R θ m y n := by
  intro y y' hy
  have h1 : cum y n = cum y' n := Finset.sum_congr rfl fun s hs ↦ hy s (Finset.mem_range.1 hs)
  simp only [fw, fol, h1, walk_congr R 0 m _ n hy]

theorem fv_past : Past n fun y ↦ fv R θ i j y n := by
  intro y y' hy
  exact congrArg₂ (fun u v : ℝ ↦ u * v) (fw_past i n hy) (fw_past j n hy)

section
variable [NeZero N]

theorem fw_sum_pos : 0 < ∑ h, Real.exp (θ * fol R m h y n) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

theorem fw_pos : 0 < fw R θ m y n := inv_pos.2 (fw_sum_pos m y n)

theorem fv_pos : 0 < fv R θ i j y n := mul_pos (fw_pos _ _ _) (fw_pos _ _ _)

omit [NeZero N] in
theorem fw_le_one : fw R θ m y n ≤ 1 := by
  refine inv_le_one_of_one_le₀ ?_
  have := Finset.single_le_sum (f := fun h ↦ Real.exp (θ * fol R m h y n))
    (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ m)
  simpa [fol_self m y n] using this

theorem fv_le_one : fv R θ i j y n ≤ 1 :=
  (mul_le_of_le_one_left (fw_pos _ _ _).le (fw_le_one i y n)).trans (fw_le_one j y n)

omit [NeZero N] in
theorem q_eq_inv (z : Fin N → ℝ) : q θ z m = (∑ h, Real.exp (θ * (z m - z h)))⁻¹ := by
  rw [q, eq_comm, inv_eq_iff_eq_inv, inv_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [← Real.exp_sub]; congr 1; ring

/-- Weights with nearby exponents are comparable. -/
theorem inv_sum_exp_le {u u' : Fin N → ℝ} {b : ℝ} (hb : ∀ h, u' h ≤ u h + b) :
    (∑ h, Real.exp (u h))⁻¹ ≤ Real.exp b * (∑ h, Real.exp (u' h))⁻¹ := by
  have h0 : ∀ u : Fin N → ℝ, 0 < ∑ h, Real.exp (u h) := fun u ↦
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  rw [← div_eq_mul_inv, le_div_iff₀ (h0 u'), inv_mul_le_iff₀ (h0 u), Finset.sum_mul]
  exact Finset.sum_le_sum fun h _ ↦ by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (hb h)

variable (hθ : 0 ≤ θ) (hR : 0 < R)
include hθ hR

theorem fw_le (hθR : θ * R ≤ 1 / 2) : fw R θ m y n ≤ Real.exp (1 / 2) * q θ (cum y n) m := by
  rw [q_eq_inv]
  refine inv_sum_exp_le fun h ↦ ?_
  have := mul_le_mul_of_nonneg_left (abs_le.1 (abs_fol_sub_le m h y n hR)).1 hθ
  linarith

theorem le_fw (hθR : θ * R ≤ 1 / 2) : q θ (cum y n) m ≤ Real.exp (1 / 2) * fw R θ m y n := by
  rw [q_eq_inv]
  refine inv_sum_exp_le fun h ↦ ?_
  have := mul_le_mul_of_nonneg_left (abs_le.1 (abs_fol_sub_le m h y n hR)).2 hθ
  linarith

theorem fv_le (hθR : θ * R ≤ 1 / 2) :
    fv R θ i j y n ≤ Real.exp 1 * (q θ (cum y n) i * q θ (cum y n) j) := by
  refine (mul_le_mul (fw_le i y n hθ hR hθR) (fw_le j y n hθ hR hθR) (fw_pos _ _ _).le
    (mul_pos (Real.exp_pos _) (q_pos _ _ _)).le).trans (le_of_eq ?_)
  rw [mul_mul_mul_comm, ← Real.exp_add]; norm_num

theorem le_fv (hθR : θ * R ≤ 1 / 2) :
    q θ (cum y n) i * q θ (cum y n) j ≤ Real.exp 1 * fv R θ i j y n := by
  refine (mul_le_mul (le_fw i y n hθ hR hθR) (le_fw j y n hθ hR hθR) (q_pos _ _ _).le
    (mul_pos (Real.exp_pos _) (fw_pos _ _ _)).le).trans (le_of_eq ?_)
  rw [mul_mul_mul_comm, ← Real.exp_add, fv]; norm_num

omit [NeZero N] hθ hR in
theorem abs_exp_sub_le {a b : ℝ} (h : |b - a| ≤ 1) : |Real.exp b - Real.exp a| ≤
    2 * |b - a| * Real.exp a := by
  have h1 := Real.abs_exp_sub_one_le h
  have e : Real.exp b - Real.exp a = (Real.exp (b - a) - 1) * Real.exp a := by
    rw [sub_mul, ← Real.exp_add]; simp
  rw [e, abs_mul, Real.abs_exp]
  exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- The followed weight of `m` changes only with the followed differences. -/
theorem abs_fw_succ_le (hθR : θ * R ≤ 1 / 2) (hθ3 : θ * 3 ≤ 1 / 2)
    (hy : ∀ j, y n j ∈ Set.Icc (0 : ℝ) 3) : |fw R θ m y (n + 1) - fw R θ m y n| ≤
      20 * θ * ∑ h, fv R θ m h y n * cut R 0 m h y n := by
  have hcut : ∀ h, cut R 0 m h y n ≤ 3 := fun h ↦ (cut_le 0 m h y n hR).trans (by
    have h1 := hy m; have h2 := hy h
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩)
  have hd : ∀ h, |θ * fol R m h y (n + 1) - θ * fol R m h y n| ≤ θ * cut R 0 m h y n := fun h ↦ by
    rw [← mul_sub, abs_mul, abs_of_nonneg hθ]
    exact mul_le_mul_of_nonneg_left (abs_fol_succ_le m h y n) hθ
  have hd1 : ∀ h, θ * cut R 0 m h y n ≤ 1 / 2 := fun h ↦
    (mul_le_mul_of_nonneg_left (hcut h) hθ).trans hθ3
  set S := ∑ h, Real.exp (θ * fol R m h y n) with hS
  set S' := ∑ h, Real.exp (θ * fol R m h y (n + 1)) with hS'
  have hS0 : 0 < S := fw_sum_pos m y n
  have hS0' : 0 < S' := fw_sum_pos m y (n + 1)
  have h1 : |S - S'| ≤ ∑ h, 2 * (θ * cut R 0 m h y n) * Real.exp (θ * fol R m h y n) := by
    rw [hS, hS', ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
    rw [abs_sub_comm]
    refine (abs_exp_sub_le ((hd h).trans ((hd1 h).trans (by norm_num)))).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith [hd h]) (Real.exp_pos _).le
  have h2 : S'⁻¹ ≤ 2 * S⁻¹ := by
    have := inv_sum_exp_le (u := fun h ↦ θ * fol R m h y (n + 1))
      (u' := fun h ↦ θ * fol R m h y n) (b := 1 / 2) fun h ↦ by
        linarith [(abs_le.1 (hd h)).1, hd1 h]
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (inv_pos.2 hS0).le)
    exact exp_le_of_le (by norm_num) (by norm_num)
  have h3 : ∀ h, S⁻¹ * Real.exp (θ * fol R m h y n) ≤ 5 * fw R θ h y n := by
    intro h
    have e1 := fw_le m y n hθ hR hθR
    have e2 := le_fw h y n hθ hR hθR
    have e3 : Real.exp (θ * fol R m h y n) ≤
        Real.exp (1 / 2) * Real.exp (θ * (cum y n m - cum y n h)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left (abs_le.1 (abs_fol_sub_le m h y n hR)).2 hθ
      linarith
    have e4 : q θ (cum y n) m * Real.exp (θ * (cum y n m - cum y n h)) = q θ (cum y n) h := by
      rw [q, q, div_mul_eq_mul_div, ← Real.exp_add]; congr 2; ring
    have e5 : Real.exp (1 / 2) * Real.exp (1 / 2) * Real.exp (1 / 2) ≤ 5 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have h1 := Real.exp_one_lt_d9
      have h2 : Real.exp (1 / 2 + 1 / 2 + 1 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
        rw [← Real.exp_add]; norm_num
      have h3 : Real.exp (1 / 2) ≤ 17 / 10 := by
        have h4 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_natCast_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rw [h2]
      nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_pos (1 : ℝ)]
    have hp := Real.exp_pos (1 / 2 : ℝ)
    calc S⁻¹ * Real.exp (θ * fol R m h y n)
        ≤ (Real.exp (1 / 2) * q θ (cum y n) m) *
          (Real.exp (1 / 2) * Real.exp (θ * (cum y n m - cum y n h))) :=
          mul_le_mul e1 e3 (Real.exp_pos _).le (mul_pos hp (q_pos _ _ _)).le
      _ = Real.exp (1 / 2) * Real.exp (1 / 2) * q θ (cum y n) h := by rw [← e4]; ring
      _ ≤ Real.exp (1 / 2) * Real.exp (1 / 2) * (Real.exp (1 / 2) * fw R θ h y n) :=
          mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = Real.exp (1 / 2) * Real.exp (1 / 2) * Real.exp (1 / 2) * fw R θ h y n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right e5 (fw_pos _ _ _).le
  have e : fw R θ m y (n + 1) - fw R θ m y n = S'⁻¹ * (S⁻¹ * (S - S')) := by
    simp only [fw, ← hS, ← hS']; field_simp
  have h4 : 0 < S⁻¹ := inv_pos.2 hS0
  have h5 : 0 < S'⁻¹ := inv_pos.2 hS0'
  rw [e, abs_mul, abs_mul, abs_of_pos h4, abs_of_pos h5]
  calc S'⁻¹ * (S⁻¹ * |S - S'|)
      ≤ (2 * S⁻¹) * (S⁻¹ * ∑ h, 2 * (θ * cut R 0 m h y n) * Real.exp (θ * fol R m h y n)) :=
        mul_le_mul h2 (mul_le_mul_of_nonneg_left h1 h4.le) (by positivity) (by positivity)
    _ = ∑ h, 4 * θ * (S⁻¹ * cut R 0 m h y n) * (S⁻¹ * Real.exp (θ * fol R m h y n)) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun h _ ↦ by ring
    _ ≤ ∑ h, 4 * θ * (S⁻¹ * cut R 0 m h y n) * (5 * fw R θ h y n) :=
        Finset.sum_le_sum fun h _ ↦ mul_le_mul_of_nonneg_left (h3 h)
          (mul_nonneg (by positivity) (mul_nonneg h4.le (cut_nonneg _ _ _ _ _ _)))
    _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        have : fw R θ m y n = S⁻¹ := rfl
        rw [fv, this]; ring

/-- The weights of the moves in round `n`, summed over all pairs. -/
def mov (R θ : ℝ) (y : ℕ → Fin N → ℝ) (n : ℕ) : ℝ :=
  ∑ m, ∑ h, fv R θ m h y n * cut R 0 m h y n

theorem abs_fv_succ_le (hθR : θ * R ≤ 1 / 2) (hθ3 : θ * 3 ≤ 1 / 2)
    (hy : ∀ j, y n j ∈ Set.Icc (0 : ℝ) 3) :
    |fv R θ i j y (n + 1) - fv R θ i j y n| ≤ 40 * θ * mov R θ y n := by
  have h0 : ∀ m, ∑ h, fv R θ m h y n * cut R 0 m h y n ≤ mov R θ y n := fun m ↦
    Finset.single_le_sum (f := fun m ↦ ∑ h, fv R θ m h y n * cut R 0 m h y n)
      (fun m _ ↦ Finset.sum_nonneg fun h _ ↦ mul_nonneg (fv_pos _ _ _ _).le
        (cut_nonneg _ _ _ _ _ _)) (Finset.mem_univ m)
  have h1 : ∀ m, |fw R θ m y (n + 1) - fw R θ m y n| ≤ 20 * θ * mov R θ y n := fun m ↦
    (abs_fw_succ_le m y n hθ hR hθR hθ3 hy).trans
      (mul_le_mul_of_nonneg_left (h0 m) (by positivity))
  have e : fv R θ i j y (n + 1) - fv R θ i j y n =
      (fw R θ i y (n + 1) - fw R θ i y n) * fw R θ j y (n + 1) +
        fw R θ i y n * (fw R θ j y (n + 1) - fw R θ j y n) := by rw [fv, fv]; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (fw_pos j y (n + 1)), abs_of_pos (fw_pos i y n)]
  have h2 := mul_le_mul (h1 i) (fw_le_one (R := R) (θ := θ) j y (n + 1)) (fw_pos _ _ _).le
    ((abs_nonneg _).trans (h1 i))
  have h3 := mul_le_mul (fw_le_one (R := R) (θ := θ) i y n) (h1 j) (abs_nonneg _) zero_le_one
  linarith

end

end HonestForecasters
