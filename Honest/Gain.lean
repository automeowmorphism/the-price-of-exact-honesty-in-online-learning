module

public import Honest.Followed

/-!
# The gain of the extra predictions
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N T : ℕ} {i a : Fin N} {x : ℕ → Fin N → ℝ}

/-- The law of the cumulative estimated losses. -/
theorem Ev_cum {n : ℕ} (hn : n ≤ T) (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    Ev T i a x (fun y ↦ f (z + cum y n)) =
      act (∏ s ∈ Finset.range n, est i a (x s)) f z := by
  induction n generalizing f with
  | zero => simp [cum, Ev_const]
  | succ n ih =>
    rw [Ev_resample (by omega : n < T), Finset.prod_range_succ, act_mul, ← ih (by omega)]
    congr 1; funext y
    rw [est_eq, act_sum_sh]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have h : cum (Function.update y n (vl i a (x n) c)) n = cum y n :=
      Finset.sum_congr rfl fun s hs ↦ Function.update_of_ne (Finset.mem_range.1 hs).ne _ _
    rw [cum_succ, h, Function.update_self, add_assoc]

section
variable [NeZero N] {θ r : ℝ}

theorem Ev_qq_mem (hia : i ≠ a) (hx : ∀ s j, x s j ∈ Set.Icc (0 : ℝ) 1) (hθ : 0 ≤ θ)
    (hT : Real.exp (18 * θ ^ 2) ^ T ≤ 101 / 100) (m h : Fin N) {n : ℕ} (hn : n ≤ T) :
    Ev T i a x (fun y ↦ q θ (cum y n) m * q θ (cum y n) h) ∈
      Set.Icc (99 / 100 * (q θ (cum x n) m * q θ (cum x n) h))
        (101 / 100 * (q θ (cum x n) m * q θ (cum x n) h)) := by
  have e : ∀ z : Fin N → ℝ, q θ z m * q θ z h = pr θ {(m, h)} z := fun z ↦ by simp [pr]
  have h0 := Ev_cum (T := T) (i := i) (a := a) (x := x) hn (pr θ {(m, h)}) 0
  simp only [zero_add] at h0
  simp only [e]
  rw [h0]
  have hB : ∀ s ∈ Finset.range n, IsAvg (est i a (x s)) (x s) := fun s _ ↦ isAvg_est hia (hx s)
  have h1 := act_prod_le (Finset.range n) (fun s ↦ est i a (x s)) x (pr θ {(m, h)}) _
    (Real.exp_pos (18 * θ ^ 2)).le (fun u hu ↦ (hB u hu).mono)
    (fun u hu z ↦ (hB u hu).act_pr_le hθ _ z) 0
  have h2 := le_act_prod (Finset.range n) (fun s ↦ est i a (x s)) x (pr θ {(m, h)}) _
    (Real.exp_pos (-(18 * θ ^ 2))).le (fun u hu ↦ (hB u hu).mono)
    (fun u hu z ↦ (hB u hu).le_act_pr hθ _ z) 0
  rw [zero_add, Finset.card_range] at h1 h2
  have h3 : Real.exp (18 * θ ^ 2) ^ n ≤ 101 / 100 :=
    (pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hn).trans hT
  have h4 : 99 / 100 ≤ Real.exp (-(18 * θ ^ 2)) ^ n := by
    rw [Real.exp_neg, inv_pow, le_inv_comm₀ (by norm_num) (by positivity)]
    exact h3.trans (by norm_num)
  have h5 : 0 ≤ pr θ {(m, h)} (∑ s ∈ Finset.range n, x s) := pr_nonneg _ _
  exact ⟨(mul_le_mul_of_nonneg_right h4 h5).trans h2,
    h1.trans (mul_le_mul_of_nonneg_right h3 h5)⟩

theorem Ev_fv_mem (hia : i ≠ a) (hx : ∀ s j, x s j ∈ Set.Icc (0 : ℝ) 1) (hθ : 0 ≤ θ)
    {R : ℝ} (hR : 0 < R) (hθR : θ * R ≤ 1 / 2)
    (hT : Real.exp (18 * θ ^ 2) ^ T ≤ 101 / 100) (m h : Fin N) {n : ℕ} (hn : n ≤ T) :
    Ev T i a x (fun y ↦ fv R θ m h y n) ∈
      Set.Icc (1 / 3 * (q θ (cum x n) m * q θ (cum x n) h))
        (3 * (q θ (cum x n) m * q θ (cum x n) h)) := by
  have h1 := Ev_qq_mem hia hx hθ hT m h hn
  have h2 := Ev_mono (T := T) (i := i) (a := a) hx fun y _ ↦ fv_le m h y n hθ hR hθR
  have h3 := Ev_mono (T := T) (i := i) (a := a) hx fun y _ ↦ le_fv m h y n hθ hR hθR
  rw [Ev_mul] at h2 h3
  have h4 := Real.exp_one_lt_d9
  have h5 := Real.exp_pos (1 : ℝ)
  have h6 := mul_pos (q_pos θ (cum x n) m) (q_pos θ (cum x n) h)
  have h7 : 0 ≤ Ev T i a x (fun y ↦ fv R θ m h y n) := Ev_nonneg hx fun y _ ↦ (fv_pos _ _ _ _).le
  constructor <;> nlinarith [h1.1, h1.2]

/-- The weighted moves of the walk on the losses. -/
def pathA (T : ℕ) (r θ : ℝ) (ξ : Fin N → ℝ) (i j : Fin N) (x : ℕ → Fin N → ℝ) : ℝ :=
  ∑ n ∈ Finset.range T, q θ (cum x n) i * q θ (cum x n) j * cut (4 * r) ξ i j x n

/-- The weighted moves of all differences. -/
def pathK (T : ℕ) (r θ : ℝ) (x : ℕ → Fin N → ℝ) : ℝ := ∑ i, ∑ j, pathA T r θ 0 i j x

/-- The prediction for the next step of the difference of `i` and `j`. -/
def pred (T : ℕ) (r θ : ℝ) (ξ : Fin N → ℝ) (i j : Fin N) (x : ℕ → Fin N → ℝ) (n : ℕ) : ℝ :=
  Ev T i j x fun y ↦ fv (16 * r) θ i j y n * ((walk r ξ i j y n).re / r)

theorem pathA_nonneg (ξ : Fin N → ℝ) (i j : Fin N) : 0 ≤ pathA T r θ ξ i j x :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mul_pos (q_pos _ _ _) (q_pos _ _ _)).le
    (cut_nonneg _ _ _ _ _ _)

/-- The parameters of the predictions. -/
structure PathSmall (N T : ℕ) (r θ : ℝ) : Prop where
  theta : 0 < θ
  rad : 0 < r
  le : θ ≤ 1 / 100
  prod : θ * r * N ^ 2 ≤ 1 / 10240
  rounds : Real.exp (18 * θ ^ 2) ^ T ≤ 101 / 100

variable (hp : PathSmall N T r θ) (hia : i ≠ a) (hx : ∀ s j, x s j ∈ Set.Icc (0 : ℝ) 1)
include hp

omit [NeZero N] in
theorem PathSmall.prod_le [NeZero N] : θ * r ≤ 1 / 10240 := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 := mul_pos hp.theta hp.rad
  have h2 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
  have := hp.prod
  nlinarith

include hia hx

/-- The weighted moves of the followed estimated differences. -/
theorem Ev_mov_le : ∑ n ∈ Finset.range T, Ev T i a x (fun y ↦ mov (16 * r) θ y n) ≤
    18 * pathK T r θ x + 200 * N ^ 2 * (r + T / r) := by
  have hr := hp.rad
  have hθ := hp.theta
  have hpr := hp.prod_le
  have hR : 0 < 16 * r := by positivity
  have hθR : θ * (16 * r) ≤ 1 / 2 := by linarith
  have hθ3 : θ * 3 ≤ 1 / 2 := by linarith [hp.le]
  set Y := ∑ n ∈ Finset.range T, Ev T i a x (fun y ↦ mov (16 * r) θ y n) with hY
  have hTV : ∀ m h, Ev T i a x (fun y ↦ ∑ n ∈ Finset.range T,
      |fv (16 * r) θ m h y (n + 1) - fv (16 * r) θ m h y n|) ≤ 40 * θ * Y := by
    intro m h
    rw [hY, ← Ev_sum, ← Ev_mul]
    refine Ev_mono hx fun y hy ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ ↦ abs_fv_succ_le m h y n hθ.le hR hθR hθ3 (hy n)
  have h1 : ∀ m h, ∑ n ∈ Finset.range T, Ev T i a x (fun y ↦
      fv (16 * r) θ m h y n * cut (16 * r) 0 m h y n) ≤
      9 * pathA T r θ 0 m h x + (64 * r * (1 + 40 * θ * Y) + 100 * (T / (16 * r))) := by
    intro m h
    have h1 := cut_compare (T := T) hia hx 0 m h (R := 4 * r) (R' := 16 * r) (L := 16 * r)
      (α := 3 * (16 * r)) (β := -(16 * r)) (by positivity) hR (by linarith) le_rfl
      (fun u w ↦ by
        have := two_clamp hR w u
        rw [show 16 * r / 4 = 4 * r by ring, norm_sub_rev, norm_sub_rev w u] at this
        linarith) (fv (16 * r) θ m h)
      (fun y n ↦ ⟨(fv_pos _ _ _ _).le, fv_le_one _ _ _ _⟩) fun n ↦ fv_past m h n
    have h2 : ∑ n ∈ Finset.range T, Ev T i a x (fun y ↦ fv (16 * r) θ m h y n) *
        cut (4 * r) 0 m h x n ≤ 3 * pathA T r θ 0 m h x := by
      rw [pathA, Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (Ev_fv_mem hia hx hθ.le hR hθR hp.rounds m h (Finset.mem_range.1 hn).le).2
        (cut_nonneg _ _ _ _ _ _)
    have h3 := hTV m h
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero, add_zero, one_pow,
      mul_one] at h1
    refine le_of_mul_le_mul_left ?_ hR
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3 * (16 * r) by positivity)
    have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * (16 * r) ^ 2 by positivity)
    have e : 16 * r * (100 * (T / (16 * r))) = T * 100 := by field_simp
    linarith
  have h2 : Y ≤ ∑ m, ∑ h, (9 * pathA T r θ 0 m h x +
      (64 * r * (1 + 40 * θ * Y) + 100 * (T / (16 * r)))) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun h _ ↦ h1 m h)
    rw [hY]
    simp only [mov, Ev_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h2
  have hY0 : 0 ≤ Y := Finset.sum_nonneg fun n _ ↦ Ev_nonneg hx fun y _ ↦
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun h _ ↦
      mul_nonneg (fv_pos _ _ _ _).le (cut_nonneg _ _ _ _ _ _)
  have h3 : 2560 * (θ * r * N ^ 2) * Y ≤ 1 / 4 * Y :=
    mul_le_mul_of_nonneg_right (by linarith [hp.prod]) hY0
  have h4 : (T : ℝ) / (16 * r) = T / r / 16 := by field_simp
  have h5 : 0 ≤ (N : ℝ) ^ 2 * (T / r) := by positivity
  have h6 : 0 ≤ (N : ℝ) ^ 2 * r := by positivity
  rw [h4] at h2
  have h7 : ∑ m, ∑ h, pathA T r θ 0 m h x = pathK T r θ x := rfl
  have h8 : 0 ≤ pathK T r θ x := Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun h _ ↦
    pathA_nonneg _ _ _
  rw [h7] at h2
  nlinarith

omit hia

/-- The extra predictions earn the weighted moves of the walk on the losses. -/
theorem pred_gain (hij : i ≠ a) (ξ : Fin N → ℝ) :
    1 / 9 * pathA T r θ ξ i a x - 5000 * (θ * r) * pathK T r θ x -
        300 * (1 + r * ∑ h, |ξ h|) ^ 2 * (r + T / r) ≤
      ∑ n ∈ Finset.range T, pred T r θ ξ i a x n * (x n i - x n a) := by
  have hr := hp.rad
  have hθ := hp.theta
  have hpr := hp.prod_le
  have hR : 0 < 16 * r := by positivity
  have hθR : θ * (16 * r) ≤ 1 / 2 := by linarith
  have hθ3 : θ * 3 ≤ 1 / 2 := by linarith [hp.le]
  have hY := Ev_mov_le hp hij hx
  set Y := ∑ n ∈ Finset.range T, Ev T i a x (fun y ↦ mov (16 * r) θ y n) with hYdef
  set V := Ev T i a x (fun y ↦ ∑ n ∈ Finset.range T,
      |fv (16 * r) θ i a y (n + 1) - fv (16 * r) θ i a y n|) with hV
  have hTV : V ≤ 40 * θ * Y := by
    rw [hV, hYdef, ← Ev_sum, ← Ev_mul]
    refine Ev_mono hx fun y hy ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ ↦ abs_fv_succ_le i a y n hθ.le hR hθR hθ3 (hy n)
  have hm0 : 0 ≤ ∑ h, |ξ h| := Finset.sum_nonneg fun h _ ↦ abs_nonneg _
  set μ := ∑ h, |ξ h|
  set W := ∑ n ∈ Finset.range T, Ev T i a x (fun y ↦ fv (16 * r) θ i a y n * cut r ξ i a y n)
    with hW
  -- the walk on the losses moves only if the one on the estimates does
  have h1 : 1 / 3 * pathA T r θ ξ i a x ≤ 3 * W + 16 * r * (1 + V) +
      400 * (1 + r * μ) ^ 2 * (T / r) := by
    have h1 := cut_compare (T := T) hij hx ξ i a (R := 4 * r) (R' := r) (L := 4 * r)
      (α := -(4 * r)) (β := 3 * (4 * r)) (by positivity) hr le_rfl (by linarith)
      (fun u w ↦ by
        have := two_clamp (show 0 < 4 * r by positivity) u w
        rw [show 4 * r / 4 = r by ring] at this
        linarith) (fv (16 * r) θ i a)
      (fun y n ↦ ⟨(fv_pos _ _ _ _).le, fv_le_one _ _ _ _⟩) fun n ↦ fv_past i a n
    have h2 : 1 / 3 * pathA T r θ ξ i a x ≤ ∑ n ∈ Finset.range T,
        Ev T i a x (fun y ↦ fv (16 * r) θ i a y n) * cut (4 * r) ξ i a x n := by
      rw [pathA, Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (Ev_fv_mem hij hx hθ.le hR hθR hp.rounds i a (Finset.mem_range.1 hn).le).1
        (cut_nonneg _ _ _ _ _ _)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * r by positivity)
    refine le_of_mul_le_mul_left ?_ (show 0 < 4 * r by positivity)
    have e : 4 * r * (400 * (1 + r * μ) ^ 2 * (T / r)) = T * (1600 * (1 + r * μ) ^ 2) := by
      field_simp; ring
    have h4 : (1 + 4 * r * μ) ^ 2 ≤ 16 * (1 + r * μ) ^ 2 := by
      have : 0 ≤ r * μ := by positivity
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ (T : ℝ) * 100 by positivity)
    linarith
  -- the walk on the estimates earns its moves
  have h2 : W ≤ ∑ n ∈ Finset.range T, pred T r θ ξ i a x n * (x n i - x n a) +
      r / 2 * (1 + V) + 9 / 2 * (T / r) := by
    have h3 : r * W ≤ Ev T i a x (fun y ↦ ∑ n ∈ Finset.range T,
        fv (16 * r) θ i a y n * ((walk r ξ i a y n).re * (y n i - y n a))) +
        r ^ 2 / 2 * (1 + V) + T * (9 / 2) := by
      have e : r ^ 2 / 2 * (1 + V) + T * (9 / 2) = Ev T i a x (fun y ↦
          r ^ 2 / 2 * (1 + ∑ n ∈ Finset.range T,
            |fv (16 * r) θ i a y (n + 1) - fv (16 * r) θ i a y n|) + T * (9 / 2)) := by
        rw [Ev_add, Ev_mul, Ev_add, Ev_const, Ev_const]
      rw [add_assoc, e, ← Ev_add, hW, ← Ev_sum, ← Ev_mul]
      refine Ev_mono hx fun y hy ↦ ?_
      have h4 := sum_mul_sub_le (fv (16 * r) θ i a y) (fun n ↦ ‖walk r ξ i a y n‖ ^ 2 / 2)
        (r ^ 2 / 2) (fun n ↦ (fv_pos _ _ _ _).le) (fun n ↦ ⟨by positivity, by
          have := pow_le_pow_left₀ (norm_nonneg _) (norm_walk_le ξ i a y n hr) 2; linarith⟩) T
      have h5 : ∀ n ∈ Finset.range T, r * (fv (16 * r) θ i a y n * cut r ξ i a y n) ≤
          fv (16 * r) θ i a y n * ((walk r ξ i a y n).re * (y n i - y n a)) +
          fv (16 * r) θ i a y n *
            -(‖walk r ξ i a y (n + 1)‖ ^ 2 / 2 - ‖walk r ξ i a y n‖ ^ 2 / 2) + 9 / 2 := by
        intro n _
        have h6 := mul_le_mul_of_nonneg_left (walk_gain ξ i a y n hr)
          (fv_pos (R := 16 * r) (θ := θ) i a y n).le
        have h7 : (y n i - y n a) ^ 2 ≤ 9 := by
          have h1 := hy n i
          have h2 := hy n a
          have h3 : 0 ≤ 3 - (y n i - y n a) := by linarith [h1.2, h2.1]
          have h4 : 0 ≤ 3 + (y n i - y n a) := by linarith [h1.1, h2.2]
          linarith [mul_nonneg h3 h4]
        have h8 : fv (16 * r) θ i a y n * ((y n i - y n a) ^ 2 / 2) ≤ 1 * (9 / 2) :=
          mul_le_mul (fv_le_one _ _ _ _) (by linarith) (by positivity) zero_le_one
        linarith
      have h6 := Finset.sum_le_sum h5
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul] at h6
      have h7 := mul_le_mul_of_nonneg_left (add_le_add_left (fv_le_one (R := 16 * r) (θ := θ) i a
        y 0) (∑ n ∈ Finset.range T, |fv (16 * r) θ i a y (n + 1) - fv (16 * r) θ i a y n|))
        (show 0 ≤ r ^ 2 / 2 by positivity)
      linarith
    have h4 : Ev T i a x (fun y ↦ ∑ n ∈ Finset.range T,
        fv (16 * r) θ i a y n * ((walk r ξ i a y n).re * (y n i - y n a))) =
        r * ∑ n ∈ Finset.range T, pred T r θ ξ i a x n * (x n i - x n a) := by
      rw [Ev_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Ev_resample (Finset.mem_range.1 hn), pred, mul_comm (Ev _ _ _ _ _), ← mul_assoc, ← Ev_mul]
      congr 1; funext y
      have hw : ∀ u, walk r ξ i a (Function.update y n u) n = walk r ξ i a y n := fun u ↦
        walk_congr _ _ _ _ _ fun k hk ↦ Function.update_of_ne hk.ne _ _
      simp only [(fv_past i a n).update y, hw, Function.update_self]
      calc _ = fv (16 * r) θ i a y n * (walk r ξ i a y n).re *
            (∑ c, ewt i a (x n) c * vl i a (x n) c i - ∑ c, ewt i a (x n) c * vl i a (x n) c a) := by
            rw [← Finset.sum_sub_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun c _ ↦ by ring
        _ = _ := by rw [vl_mean hij, vl_mean hij]; field_simp
    rw [h4] at h3
    refine le_of_mul_le_mul_left ?_ hr
    have e : r * (9 / 2 * (T / r)) = T * (9 / 2) := by field_simp
    linarith
  -- the variation of the weights
  have h3 : r * V ≤ 40 * (θ * r) * (18 * pathK T r θ x + 200 * N ^ 2 * (r + T / r)) := by
    have := mul_le_mul_of_nonneg_left (hTV.trans (mul_le_mul_of_nonneg_left hY
      (show 0 ≤ 40 * θ by positivity))) hr.le
    linarith
  have h4 : 0 ≤ r + T / r := by positivity
  have h5 : 8000 * (θ * r * N ^ 2) * (r + T / r) ≤ 1 * (r + T / r) :=
    mul_le_mul_of_nonneg_right (by linarith [hp.prod]) h4
  have h6 : 1 ≤ (1 + r * μ) ^ 2 := one_le_pow₀ (by linarith [mul_nonneg hr.le hm0])
  have h7 : 0 ≤ (T : ℝ) / r := by positivity
  have h8 := mul_le_mul_of_nonneg_right h6 h7
  have h9 := mul_le_mul_of_nonneg_right h6 hr.le
  have h10 : 0 ≤ θ * r * pathK T r θ x := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun h _ ↦ pathA_nonneg _ _ _)
  linarith

end

end HonestForecasters
