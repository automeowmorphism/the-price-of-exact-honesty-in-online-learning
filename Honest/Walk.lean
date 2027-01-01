module

public import Honest.Average

/-!
# Projected walks

A walk in the plane is projected to a ball after every step and then rotated. The projected parts
are earned by the prediction that uses the current position, and two walks with different radii
have comparable projected parts.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace HonestForecasters

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The projection to the ball of radius `R`. -/
def clamp (R : ℝ) (u : H) : H := (min 1 (R / ‖u‖)) • u

variable {R : ℝ}

theorem clamp_of_le (_hR : 0 < R) {u : H} (h : ‖u‖ ≤ R) : clamp R u = u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [clamp]
  · rw [clamp, min_eq_left, one_smul]
    rwa [one_le_div (norm_pos_iff.2 hu)]

theorem clamp_of_ge (hR : 0 < R) {u : H} (h : R ≤ ‖u‖) : clamp R u = (R / ‖u‖) • u := by
  rw [clamp, min_eq_right]
  rwa [div_le_one (hR.trans_le h)]

theorem norm_clamp_le (hR : 0 < R) (u : H) : ‖clamp R u‖ ≤ R := by
  rcases le_total ‖u‖ R with h | h
  · rwa [clamp_of_le hR h]
  · have hu := hR.trans_le h
    rw [clamp_of_ge hR h, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hu.ne']

/-- The removed part points outwards. -/
theorem inner_clamp_sub (hR : 0 < R) (u : H) : ⟪clamp R u, u - clamp R u⟫_ℝ = R * ‖u - clamp R u‖ := by
  rcases le_total ‖u‖ R with h | h
  · simp [clamp_of_le hR h]
  · have hu := hR.trans_le h
    have e : u - clamp R u = (1 - R / ‖u‖) • u := by rw [clamp_of_ge hR h, sub_smul, one_smul]
    have h1 : 0 ≤ 1 - R / ‖u‖ := by rw [sub_nonneg, div_le_one hu]; exact h
    rw [e, clamp_of_ge hR h, norm_smul, Real.norm_of_nonneg h1, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp

theorem clamp_isometry (Q : H ≃ₗᵢ[ℝ] H) (u : H) : clamp R (Q u) = Q (clamp R u) := by
  simp [clamp]

/-- The projection does not increase distances. -/
theorem norm_clamp_sub_le (hR : 0 < R) (u v : H) : ‖clamp R u - clamp R v‖ ≤ ‖u - v‖ := by
  have key : ∀ u v : H, 0 ≤ ⟪clamp R u - clamp R v, u - clamp R u⟫_ℝ := by
    intro u v
    rw [inner_sub_left, inner_clamp_sub hR]
    have := (real_inner_le_norm (clamp R v) (u - clamp R u)).trans
      (mul_le_mul_of_nonneg_right (norm_clamp_le hR v) (norm_nonneg _))
    linarith
  have h1 := key u v
  have h2 := key v u
  set a := clamp R u
  set b := clamp R v
  have h3 : ‖a - b‖ ^ 2 ≤ ⟪a - b, u - v⟫_ℝ := by
    have e : ⟪a - b, u - v⟫_ℝ = ⟪a - b, u - a⟫_ℝ + ⟪b - a, v - b⟫_ℝ + ⟪a - b, a - b⟫_ℝ := by
      rw [show b - a = -(a - b) by abel, inner_neg_left, ← sub_eq_add_neg, ← inner_sub_right,
        ← inner_add_right]
      congr 1; abel
    rw [e, real_inner_self_eq_norm_sq]; linarith
  have h4 := h3.trans (real_inner_le_norm _ _)
  rcases (norm_nonneg (a - b)).eq_or_lt with h | h
  · rw [← h]; exact norm_nonneg _
  · nlinarith

/-- Projections to two balls with different radii. -/
theorem two_clamp (hR : 0 < R) (u w : H) : ‖clamp R u - clamp (R / 4) w‖ ^ 2 ≤
    ‖u - w‖ ^ 2 - R * ‖u - clamp R u‖ + 3 * R * ‖w - clamp (R / 4) w‖ := by
  have hR4 : 0 < R / 4 := by positivity
  have h1 := inner_clamp_sub hR u
  have h2 := norm_clamp_le hR u
  have h3 := norm_clamp_le hR4 w
  set p := clamp R u
  set v := clamp (R / 4) w
  have h4 : 3 / 4 * R * ‖u - p‖ ≤ ⟪p - v, u - p⟫_ℝ := by
    have := (real_inner_le_norm v (u - p)).trans
      (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
    rw [inner_sub_left, h1]; linarith
  have h5 : ⟪p - v, w - v⟫_ℝ ≤ 5 / 4 * R * ‖w - v‖ := by
    refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith [norm_sub_le p v]
  have h6 := norm_add_sq_real (p - v) ((u - p) - (w - v))
  rw [show p - v + ((u - p) - (w - v)) = u - w by abel, inner_sub_right] at h6
  have h7 := mul_nonneg hR.le (norm_nonneg (u - p))
  have h8 := mul_nonneg hR.le (norm_nonneg (w - v))
  nlinarith [sq_nonneg ‖(u - p) - (w - v)‖]

/-! ## The walk -/

variable {N : ℕ}

/-- The rotation by the angle `-∑ ξ h * v h`. -/
def rot (ξ v : Fin N → ℝ) : ℂ := Complex.exp (((-∑ h, ξ h * v h : ℝ) : ℂ) * Complex.I)

theorem norm_rot (ξ v : Fin N → ℝ) : ‖rot ξ v‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem rot_add (ξ v v' : Fin N → ℝ) : rot ξ (v + v') = rot ξ v * rot ξ v' := by
  rw [rot, rot, rot, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
  congr 3
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

theorem rot_zero (ξ : Fin N → ℝ) : rot ξ 0 = 1 := by simp [rot]

theorem zero_rot (v : Fin N → ℝ) : rot 0 v = 1 := by simp [rot]

theorem rot_ne_zero (ξ v : Fin N → ℝ) : rot ξ v ≠ 0 := Complex.exp_ne_zero _

theorem clamp_rot (ξ v : Fin N → ℝ) (u : ℂ) : clamp R (rot ξ v * u) = rot ξ v * clamp R u := by
  simp only [clamp, norm_mul, norm_rot, one_mul, mul_smul_comm]

variable (R) (ξ : Fin N → ℝ) (i j : Fin N) (y : ℕ → Fin N → ℝ) (n : ℕ)

/-- The walk with steps `y n i - y n j`, projected to the ball of radius `R` and rotated. -/
def walk : ℕ → ℂ
  | 0 => 0
  | n + 1 => rot ξ (y n) * clamp R (walk n + ((y n i - y n j : ℝ) : ℂ))

/-- The size of the part that is removed in round `n`. -/
def cut : ℝ :=
  ‖walk R ξ i j y n + ((y n i - y n j : ℝ) : ℂ) -
    clamp R (walk R ξ i j y n + ((y n i - y n j : ℝ) : ℂ))‖

theorem cut_nonneg : 0 ≤ cut R ξ i j y n := norm_nonneg _

variable {R} in
theorem norm_walk_le (hR : 0 < R) : ‖walk R ξ i j y n‖ ≤ R := by
  cases n with
  | zero => rw [walk, norm_zero]; exact hR.le
  | succ n => rw [walk, norm_mul, norm_rot, one_mul]; exact norm_clamp_le hR _

variable {R} in
theorem norm_walk_succ : ‖walk R ξ i j y (n + 1)‖ =
    ‖clamp R (walk R ξ i j y n + ((y n i - y n j : ℝ) : ℂ))‖ := by
  rw [walk, norm_mul, norm_rot, one_mul]

variable {y} in
/-- The walk depends on the past only. -/
theorem walk_congr {y' : ℕ → Fin N → ℝ} (h : ∀ m < n, y m = y' m) :
    walk R ξ i j y n = walk R ξ i j y' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [walk, walk, ih fun m hm ↦ h m (by omega), h n (by omega)]

variable {R} in
theorem norm_sub_clamp_le (hR : 0 < R) {s : ℂ} (hs : ‖s‖ ≤ R) (d : ℂ) :
    ‖s + d - clamp R (s + d)‖ ≤ ‖d‖ := by
  rcases le_total ‖s + d‖ R with h | h
  · rw [clamp_of_le hR h]; simp
  · have h0 := hR.trans_le h
    have e : s + d - clamp R (s + d) = (1 - R / ‖s + d‖) • (s + d) := by
      rw [clamp_of_ge hR h, sub_smul, one_smul]
    have h1 : 0 ≤ 1 - R / ‖s + d‖ := by rw [sub_nonneg, div_le_one h0]; exact h
    rw [e, norm_smul, Real.norm_of_nonneg h1, sub_mul, one_mul, div_mul_cancel₀ _ h0.ne']
    linarith [norm_add_le s d]

variable {R} in
theorem cut_le (hR : 0 < R) : cut R ξ i j y n ≤ |y n i - y n j| := by
  refine (norm_sub_clamp_le hR (norm_walk_le ξ i j y n hR) _).trans (le_of_eq ?_)
  rw [Complex.norm_real, Real.norm_eq_abs]

variable {R} in
/-- Predicting the next step by the current position earns the removed part. -/
theorem walk_gain (hR : 0 < R) : R * cut R ξ i j y n ≤
    (walk R ξ i j y n).re * (y n i - y n j) -
      (‖walk R ξ i j y (n + 1)‖ ^ 2 - ‖walk R ξ i j y n‖ ^ 2) / 2 + (y n i - y n j) ^ 2 / 2 := by
  rw [norm_walk_succ, cut]
  set s := walk R ξ i j y n
  set d := y n i - y n j
  have h1 := inner_clamp_sub hR (s + (d : ℂ))
  have h2 := norm_add_sq_real (clamp R (s + (d : ℂ))) (s + d - clamp R (s + (d : ℂ)))
  have h3 := norm_add_sq_real s (d : ℂ)
  rw [add_sub_cancel] at h2
  have h4 : ⟪s, (d : ℂ)⟫_ℝ = s.re * d := by
    rw [Complex.inner]; simp [mul_comm]
  rw [h4, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h3
  nlinarith [sq_nonneg ‖s + d - clamp R (s + (d : ℂ))‖]

variable {R y} in
/-- Two walks with the same steps from some time on stay close. -/
theorem norm_walk_sub_le (hR : 0 < R) {y' : ℕ → Fin N → ℝ} {m : ℕ}
    (h : ∀ n, m ≤ n → y' n = y n) (hn : m ≤ n) :
    ‖walk R ξ i j y' n - walk R ξ i j y n‖ ≤ ‖walk R ξ i j y' m - walk R ξ i j y m‖ := by
  induction n, hn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih =>
    refine le_trans ?_ ih
    rw [walk, walk, h n hn, ← mul_sub, norm_mul, norm_rot, one_mul]
    refine (norm_clamp_sub_le hR _ _).trans (le_of_eq ?_)
    congr 1; ring

theorem norm_rot_sub_one_le (v : Fin N → ℝ) {b : ℝ} (hv : ∀ h, |v h| ≤ b) :
    ‖rot ξ v - 1‖ ≤ b * ∑ h, |ξ h| := by
  have h1 : ‖rot ξ v - 1‖ ≤ ‖(-∑ h, ξ h * v h : ℝ)‖ := by
    rw [rot, mul_comm]; exact Real.norm_exp_I_mul_ofReal_sub_one_le
  refine h1.trans ?_
  rw [norm_neg, Real.norm_eq_abs, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hv h) (abs_nonneg _)

/-- The sum of the steps of the walk with slowly changing coefficients. -/
theorem norm_sum_steps_le (hR : 0 < R) (g : ℕ → ℂ) (T : ℕ) :
    ‖∑ n ∈ Finset.range T, g n * ((rot ξ (∑ m ∈ Finset.range n, y m))⁻¹ *
      ((y n i - y n j : ℝ) : ℂ))‖ ≤ ∑ n ∈ Finset.range T, ‖g n‖ * cut R ξ i j y n +
        R * (‖g T‖ + ∑ n ∈ Finset.range T, ‖g (n + 1) - g n‖) := by
  have h0 : ∀ v : Fin N → ℝ, ‖(rot ξ v)⁻¹‖ = 1 := fun v ↦ by rw [norm_inv, norm_rot, inv_one]
  set Z : ℕ → ℂ := fun n ↦ (rot ξ (∑ m ∈ Finset.range n, y m))⁻¹ * walk R ξ i j y n with hZ
  have key : ∀ T, ‖∑ n ∈ Finset.range T, g n * ((rot ξ (∑ m ∈ Finset.range n, y m))⁻¹ *
      ((y n i - y n j : ℝ) : ℂ)) - g T * Z T‖ ≤ ∑ n ∈ Finset.range T, ‖g n‖ * cut R ξ i j y n +
        R * ∑ n ∈ Finset.range T, ‖g (n + 1) - g n‖ := by
    intro T
    induction T with
    | zero => simp [hZ, walk]
    | succ T ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      set u := walk R ξ i j y T + ((y T i - y T j : ℝ) : ℂ) with hu
      have e1 : Z (T + 1) = (rot ξ (∑ m ∈ Finset.range T, y m))⁻¹ * clamp R u := by
        simp only [hZ]
        rw [Finset.sum_range_succ, rot_add, walk, mul_inv, mul_assoc,
          inv_mul_cancel_left₀ (rot_ne_zero _ _)]
      have e2 : ((y T i - y T j : ℝ) : ℂ) = (u - clamp R u) + clamp R u - walk R ξ i j y T := by
        rw [hu]; ring
      set S := ∑ n ∈ Finset.range T, g n * ((rot ξ (∑ m ∈ Finset.range n, y m))⁻¹ *
        ((y n i - y n j : ℝ) : ℂ))
      set r := (rot ξ (∑ m ∈ Finset.range T, y m))⁻¹
      have e3 : S + g T * (r * ((y T i - y T j : ℝ) : ℂ)) - g (T + 1) * Z (T + 1) =
          (S - g T * Z T) + g T * (r * (u - clamp R u)) - (g (T + 1) - g T) * Z (T + 1) := by
        rw [e1, e2]; simp only [hZ]; ring
      rw [e3]
      have h1 : ‖g T * (r * (u - clamp R u))‖ = ‖g T‖ * cut R ξ i j y T := by
        rw [norm_mul, norm_mul, h0, one_mul, cut]
      have h2 : ‖(g (T + 1) - g T) * Z (T + 1)‖ ≤ ‖g (T + 1) - g T‖ * R := by
        rw [norm_mul, e1, norm_mul, h0, one_mul]
        exact mul_le_mul_of_nonneg_left (norm_clamp_le hR _) (norm_nonneg _)
      refine (norm_sub_le _ _).trans ?_
      have h3 := norm_add_le (S - g T * Z T) (g T * (r * (u - clamp R u)))
      linarith
  have h1 := key T
  have h2 : ‖g T * Z T‖ ≤ R * ‖g T‖ := by
    simp only [hZ]
    rw [norm_mul, norm_mul, h0, one_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_walk_le ξ i j y T hR) (norm_nonneg _)
  have h3 := norm_sub_norm_le (∑ n ∈ Finset.range T,
    g n * ((rot ξ (∑ m ∈ Finset.range n, y m))⁻¹ * ((y n i - y n j : ℝ) : ℂ))) (g T * Z T)
  linarith

/-! ## Summation by parts -/

/-- A telescoping sum with slowly changing weights. -/
theorem sum_mul_sub_le (m E : ℕ → ℝ) (B : ℝ) (hm : ∀ n, 0 ≤ m n) (hE : ∀ n, E n ∈ Set.Icc 0 B)
    (T : ℕ) : ∑ n ∈ Finset.range T, m n * -(E (n + 1) - E n) ≤
      B * (m 0 + ∑ n ∈ Finset.range T, |m (n + 1) - m n|) := by
  have key : ∑ n ∈ Finset.range T, m n * -(E (n + 1) - E n) ≤
      B * (m 0 + ∑ n ∈ Finset.range T, |m (n + 1) - m n|) - m T * E T := by
    induction T with
    | zero =>
      have := mul_le_mul_of_nonneg_left (hE 0).2 (hm 0)
      simp; linarith
    | succ T ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : (m (T + 1) - m T) * E (T + 1) ≤ B * |m (T + 1) - m T| := by
        have h2 := mul_le_mul_of_nonneg_right (le_abs_self (m (T + 1) - m T)) (hE (T + 1)).1
        have h3 := mul_le_mul_of_nonneg_left (hE (T + 1)).2 (abs_nonneg (m (T + 1) - m T))
        linarith
      linarith
  have := mul_nonneg (hm T) (hE T).1
  linarith

end HonestForecasters
