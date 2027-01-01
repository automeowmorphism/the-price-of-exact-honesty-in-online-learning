module

public import Honest.Field
public import Honest.Gain
public import Honest.Sine

/-!
# The error field as a sum of waves

Near the followed differences the error field is a finite sum of waves with slowly changing
coefficients. The sum of each wave along the losses is bounded by the moves of its own walk.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

open scoped ContDiff

variable {N : ℕ}

/-! ## Expansion in letters -/

theorem sum_words_prod {Λ : Type*} [Fintype Λ] {m : ℕ} (G : Fin N → Λ → ℂ)
    (F : (Fin m → Fin N) → ℂ) : ∑ w : Fin m → Fin N, (∏ a, ∑ p, G (w a) p) * F w =
      ∑ ζ : Fin m → Fin N × Λ, (∏ a, G (ζ a).1 (ζ a).2) * F fun a ↦ (ζ a).1 := by
  classical
  rw [← (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ ↦ Fin N) fun _ ↦ Λ).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul]
  rfl

theorem sum_prod_words {Λ : Type*} [Fintype Λ] (m : ℕ) (κ : Λ → ℝ) :
    ∑ ζ : Fin m → Λ, ∏ a, κ (ζ a) = (∑ p, κ p) ^ m := by
  classical
  have := Finset.prod_univ_sum (fun _ : Fin m ↦ (Finset.univ : Finset Λ)) fun _ p ↦ κ p
  rw [Fintype.piFinset_univ] at this
  rw [← this]; simp

theorem sum_succ_mul_pow_le {b : ℝ} (hb : 0 ≤ b) (h : b ≤ 1 / 2) (M : ℕ) :
    ∑ m ∈ Finset.range M, (m + 1) * b ^ m ≤ 4 := by
  have key : ∑ m ∈ Finset.range M, ((m : ℝ) + 1) * (1 / 2) ^ m ≤
      4 - (2 * M + 4) * (1 / 2) ^ M := by
    induction M with
    | zero => norm_num
    | succ M ih => rw [Finset.sum_range_succ, pow_succ]; push_cast; linarith
  have h1 : ∑ m ∈ Finset.range M, ((m : ℝ) + 1) * b ^ m ≤
      ∑ m ∈ Finset.range M, ((m : ℝ) + 1) * (1 / 2) ^ m :=
    Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb h m) (by positivity)
  have : (0 : ℝ) ≤ (2 * M + 4) * (1 / 2) ^ M := by positivity
  linarith

/-- The coefficient of the wave with number `p`. -/
def cw (r : ℝ) (p : ℕ × Bool) : ℂ :=
  (40 * r * sineB p.1 * (if p.2 then 1 else -1) : ℝ) / (2 * Complex.I)

/-- The frequency of the wave with number `p`. -/
def nw (r : ℝ) (p : ℕ × Bool) : ℝ := (if p.2 then 1 else -1) * (2 * Real.pi * p.1 / (40 * r))

theorem norm_cw {r : ℝ} (hr : 0 < r) (p : ℕ × Bool) : ‖cw r p‖ = 20 * r * |sineB p.1| := by
  have h : |(if p.2 then 1 else -1 : ℝ)| = 1 := by split_ifs <;> simp
  rw [cw, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_mul, h, mul_one, abs_mul,
    abs_of_pos (by positivity : 0 < 40 * r), norm_mul, Complex.norm_ofNat, Complex.norm_I]
  ring

theorem abs_nw_le {r : ℝ} (hr : 0 < r) (p : ℕ × Bool) : r * (2 * |nw r p|) ≤ p.1 := by
  have h : |(if p.2 then 1 else -1 : ℝ)| = 1 := by split_ifs <;> simp
  rw [nw, abs_mul, h, one_mul, abs_of_nonneg (by positivity)]
  have := Real.pi_lt_four
  have h2 : r * (2 * (2 * Real.pi * p.1 / (40 * r))) = Real.pi / 10 * p.1 := by field_simp; ring
  rw [h2]
  exact mul_le_of_le_one_left (by positivity) (by linarith)

/-- The finite sine series as a sum of waves. -/
theorem sum_waves (r t : ℝ) (R : ℕ) :
    ((40 * r * ∑ n ∈ Finset.range R, sineB n * Real.sin (2 * Real.pi * n * (t / (40 * r))) : ℝ) :
      ℂ) = ∑ p : Fin R × Bool, cw r (p.1, p.2) * Complex.exp ((nw r (p.1, p.2) * t : ℝ) *
        Complex.I) := by
  rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_range, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [cw, nw, ite_true, Bool.false_eq_true, ite_false]
  set u : ℝ := 2 * Real.pi * (n : ℕ) * (t / (40 * r)) with hu
  rw [show (1 : ℝ) * (2 * Real.pi * (n : ℕ) / (40 * r)) * t = u by rw [hu]; ring,
    show (-1 : ℝ) * (2 * Real.pi * (n : ℕ) / (40 * r)) * t = -u by rw [hu]; ring]
  push_cast
  rw [Complex.sin]
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  field_simp
  rw [Complex.I_sq]
  ring

section
variable [NeZero N]

/-- Weights at nearby points are comparable. -/
theorem om_near {θ b : ℝ} (hθ : 0 ≤ θ) (hb : 4 * (θ * b) ≤ 1) {u z : Fin N → ℝ} {i : Fin N}
    (h : ∀ m, |u m - (z m - z i)| ≤ b) (m a : Fin N) : om θ m a u ≤ 3 * om θ m a z := by
  have key : ∀ m, q θ u m ≤ Real.exp (1 / 2) * q θ z m := fun m ↦ by
    rw [q_eq_inv, q_eq_inv]
    refine inv_sum_exp_le fun k ↦ ?_
    have h1 := abs_le.1 (h m)
    have h2 := abs_le.1 (h k)
    nlinarith [mul_le_mul_of_nonneg_left (show z m - z k ≤ u m - u k + 2 * b by linarith) hθ]
  rw [om_eq, om_eq]
  refine (mul_le_mul (key m) (key a) (q_pos _ _ _).le
    (mul_pos (Real.exp_pos _) (q_pos _ _ _)).le).trans ?_
  rw [mul_mul_mul_comm, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right ?_ (mul_pos (q_pos _ _ _) (q_pos _ _ _)).le
  norm_num; linarith [Real.exp_one_lt_d9]

omit [NeZero N] in
/-- The error field does not change when all losses move by the same amount. -/
theorem efld_add_const (θ : ℝ) (k : ℕ) (i j : Fin N) (x : ℕ → Fin N → ℝ) (n : ℕ) (z : Fin N → ℝ)
    (c : ℝ) : efld θ k i j x n (z + fun _ ↦ c) = efld θ k i j x n z := by
  have hq : ∀ r (z : Fin N → ℝ) m, q r (z + fun _ ↦ c) m = q r z m := fun r z m ↦ by
    simp [q_eq_inv]
  have h1 : act (sh (fun _ ↦ c) 1) (trf θ i j) = trf θ i j := by
    funext z; rw [act_sh, one_mul]; simp [trf, mq, hq]
  have h2 : efld θ k i j x n (z + fun _ ↦ c) =
      act (sh (fun _ ↦ c) 1) (efld θ k i j x n) z := by rw [act_sh, one_mul]
  rw [h2, efld, act_mul_comm, h1]

/-! ## The followed point -/

/-- The followed differences with expert `i`. -/
def fpt (r : ℝ) (i : Fin N) (x : ℕ → Fin N → ℝ) (n : ℕ) (h : Fin N) : ℝ := fol (4 * r) h i x n

omit [NeZero N] in
theorem abs_fpt_sub_le {r : ℝ} (hr : 0 < r) (i : Fin N) (x : ℕ → Fin N → ℝ) (n : ℕ) (h : Fin N) :
    |fpt r i x n h - (cum x n h - cum x n i)| ≤ 4 * r :=
  abs_fol_sub_le h i x n (by positivity)

variable {θ r σ : ℝ} {T k : ℕ} {i j : Fin N} {x : ℕ → Fin N → ℝ}

section
variable (hp : PathSmall N T r θ) (h : Tiny θ (16 * θ) T (k + 1) σ) (hij : i ≠ j)
  (hx : ∀ s, ∀ m, x s m ∈ Set.Icc (0 : ℝ) 1)
include hp

theorem PathSmall.near : 4 * (θ * (4 * r + 1)) ≤ 1 := by
  linarith [hp.prod_le, hp.le]

omit [NeZero N] in
include hx in
theorem cut_le_one (ξ : Fin N → ℝ) (m a : Fin N) (n : ℕ) : cut (4 * r) ξ m a x n ≤ 1 := by
  have hr := hp.rad
  refine (cut_le (R := 4 * r) ξ m a x n (by positivity)).trans ?_
  have h1 := hx n m; have h2 := hx n a
  exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- The moves of the followed point in round `n`, with weights. -/
theorem fpt_line (n : ℕ) (hx : ∀ s, ∀ m, x s m ∈ Set.Icc (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (m a : Fin N) :
    om θ m a (fpt r i x n + s • (fpt r i x (n + 1) - fpt r i x n)) ≤ 3 * om θ m a (cum x n) := by
  have hr := hp.rad
  refine om_near (i := i) hp.theta.le hp.near (fun b ↦ ?_) m a
  have h1 := abs_fpt_sub_le hr i x n b
  have h2 : |fpt r i x (n + 1) b - fpt r i x n b| ≤ 1 :=
    (abs_fol_succ_le b i x n).trans (cut_le_one hp hx 0 b i n)
  have h3 : |s * (fpt r i x (n + 1) b - fpt r i x n b)| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans h2
  have e : (fpt r i x n + s • (fpt r i x (n + 1) - fpt r i x n)) b - (cum x n b - cum x n i) =
      (fpt r i x n b - (cum x n b - cum x n i)) + s * (fpt r i x (n + 1) b - fpt r i x n b) := by
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h1 h3)

/-- The weighted moves of the followed point. -/
def mvs (r θ : ℝ) (i : Fin N) (x : ℕ → Fin N → ℝ) (n : ℕ) : ℝ :=
  ∑ a, om θ i a (cum x n) * cut (4 * r) 0 a i x n

omit hp in
theorem mvs_nonneg (n : ℕ) : 0 ≤ mvs r θ i x n :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg (mq_pos _ _).le (cut_nonneg _ _ _ _ _ _)

omit hp in
theorem sum_mvs_le : ∑ n ∈ Finset.range T, mvs r θ i x n ≤ pathK T r θ x := by
  have h1 : ∑ n ∈ Finset.range T, mvs r θ i x n = ∑ a, pathA T r θ 0 a i x := by
    simp only [mvs, pathA]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun n _ ↦ by rw [om_eq]; ring
  rw [h1, pathK]
  exact Finset.sum_le_sum fun a _ ↦ Finset.single_le_sum (f := fun b ↦ pathA T r θ 0 a b x)
    (fun b _ ↦ pathA_nonneg _ _ _) (Finset.mem_univ i)

/-- The coefficient of a wave. -/
def wcf (θ r : ℝ) (k : ℕ) (i j : Fin N) (x : ℕ → Fin N → ℝ) (w : List (Fin N)) (ξ : Fin N → ℝ)
    (n : ℕ) : ℂ := (Dw w (efld θ k i j x n) (fpt r i x n) : ℂ) * rot ξ (fpt r i x n)

omit [NeZero N] hp in
theorem eps_nonneg {σ : ℝ} (hσ : 0 ≤ σ) : 0 ≤ eps N k σ := by unfold eps; positivity

include h hij hx

theorem norm_wcf_le (w : List (Fin N)) (ξ : Fin N → ℝ) {n : ℕ} (hn : n ≤ T) :
    ‖wcf θ r k i j x w ξ n‖ ≤ eps N k σ * ((8 * θ) ^ w.length * w.length.factorial) *
      (3 * om θ i j (cum x n)) := by
  rw [wcf, norm_mul, norm_rot, mul_one, Complex.norm_real, Real.norm_eq_abs]
  refine (abs_Dw_efld_le h hij hx hn w hij.symm (.inl rfl) _).trans
    (mul_le_mul_of_nonneg_left ?_ ?_)
  · have := fpt_line (i := i) hp n hx (s := 0) (by simp) i j
    simpa using this
  · have := eps_nonneg (N := N) (k := k) h.sigma_nonneg
    have := h.eta
    positivity

/-- The coefficient of a wave changes slowly. -/
theorem norm_wcf_succ_le (w : List (Fin N)) (ξ : Fin N → ℝ) (hξ : ∀ a, a ≠ i → a ∉ w → ξ a = 0)
    {n : ℕ} (hn : n < T) : ‖wcf θ r k i j x w ξ (n + 1) - wcf θ r k i j x w ξ n‖ ≤
      eps N k σ * ((8 * θ) ^ w.length * w.length.factorial) *
        (1 / T + 3 * (8 * θ * (w.length + 1) + ∑ a, |ξ a|) * mvs r θ i x n) := by
  have hr := hp.rad
  have hθ := hp.theta
  have hT : (0 : ℝ) < T := by exact_mod_cast (Nat.zero_le n).trans_lt hn
  set K := eps N k σ * ((8 * θ) ^ w.length * w.length.factorial) with hK
  have hε := eps_nonneg (N := N) (k := k) h.sigma_nonneg
  have hK0 : 0 ≤ K := by positivity
  set c := fpt r i x n with hc
  set c' := fpt r i x (n + 1) with hc'
  set e := efld θ k i j x n
  set e' := efld θ k i j x (n + 1)
  have hd : ∀ a, |(c' - c) a| ≤ cut (4 * r) 0 a i x n := fun a ↦ abs_fol_succ_le a i x n
  have hdi : (c' - c) i = 0 := by
    simp only [hc, hc', Pi.sub_apply, fpt, fol_self, sub_zero]
  have h1 : |Dw w e' c' - Dw w e c'| ≤ K * (1 / T) := by
    rw [mul_one_div, le_div_iff₀ hT, mul_comm]
    exact abs_Dw_efld_succ_le h hij hx hn w c'
  have h2 : |Dw w e c' - Dw w e c| ≤ K * (3 * (8 * θ * (w.length + 1)) * mvs r θ i x n) := by
    obtain ⟨s, hs, hs'⟩ := exists_line ((contDiff_Dw (contDiff_efld θ k i j x n) w).differentiable
      (by simp)) (c' - c) c zero_lt_one
    rw [one_smul, add_sub_cancel, one_mul] at hs'
    rw [hs', D_eq_sum, mvs, Finset.mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    by_cases ha : a = i
    · subst ha
      rw [hdi, zero_mul, abs_zero]
      exact mul_nonneg hK0 (mul_nonneg (by positivity)
        (mul_nonneg (mq_pos _ _).le (cut_nonneg _ _ _ _ _ _)))
    · have h3 := abs_Dw_efld_le h hij hx hn.le (a :: w) ha (.inr (List.mem_cons_self))
        (c + s • (c' - c))
      have h4 := fpt_line (i := i) hp n hx (s := s) ⟨hs.1.le, hs.2.le⟩ i a
      rw [abs_mul]
      have h5 : eps N k σ * ((8 * θ) ^ (a :: w).length * (a :: w).length.factorial) =
          K * (8 * θ * (w.length + 1)) := by
        rw [hK, List.length_cons, pow_succ, Nat.factorial_succ]; push_cast; ring
      rw [h5] at h3
      have h6 := h3.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
      refine (mul_le_mul (hd a) h6 (abs_nonneg _) (cut_nonneg _ _ _ _ _ _)).trans (le_of_eq ?_)
      ring
  have h3 : ‖(Dw w e c : ℂ) * (rot ξ c' - rot ξ c)‖ ≤
      K * (3 * (∑ a, |ξ a|) * mvs r θ i x n) := by
    have e1 : rot ξ c' - rot ξ c = rot ξ c * (rot ξ (c' - c) - 1) := by
      rw [mul_sub, ← rot_add, add_sub_cancel, mul_one]
    have h4 : ‖rot ξ (c' - c) - 1‖ ≤ ∑ a, |ξ a| * |(c' - c) a| := by
      have : ‖rot ξ (c' - c) - 1‖ ≤ ‖(-∑ a, ξ a * (c' - c) a : ℝ)‖ := by
        rw [rot, mul_comm]; exact Real.norm_exp_I_mul_ofReal_sub_one_le
      refine this.trans ?_
      rw [norm_neg, Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      exact Finset.sum_congr rfl fun a _ ↦ abs_mul _ _
    rw [e1, norm_mul, norm_mul, norm_rot, one_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left h4 (abs_nonneg _)).trans ?_
    rw [mvs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have hr0 : 0 ≤ K * (3 * (∑ a, |ξ a|) * (om θ i a (cum x n) * cut (4 * r) 0 a i x n)) :=
      mul_nonneg hK0 (mul_nonneg (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        (mul_nonneg (mq_pos _ _).le (cut_nonneg _ _ _ _ _ _)))
    by_cases ha : a = i
    · subst ha; rw [hdi, abs_zero, mul_zero, mul_zero]; exact hr0
    by_cases haw : a ∈ w
    · have h5 := abs_Dw_efld_le h hij hx hn.le w ha (.inr haw) c
      have h6 := fpt_line (i := i) hp n hx (s := 0) (by simp) i a
      rw [zero_smul, add_zero] at h6
      have h7 := h5.trans (mul_le_mul_of_nonneg_left h6 hK0)
      have h8 : |ξ a| ≤ ∑ a, |ξ a| := Finset.single_le_sum (f := fun a ↦ |ξ a|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ a)
      have h9 := mul_le_mul h7 (mul_le_mul h8 (hd a) (abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
        (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_nonneg hK0 (mul_nonneg (by norm_num) (mq_pos _ _).le))
      refine h9.trans (le_of_eq ?_)
      ring
    · rw [hξ a ha haw, abs_zero, zero_mul, mul_zero]; exact hr0
  have e2 : wcf θ r k i j x w ξ (n + 1) - wcf θ r k i j x w ξ n =
      ((Dw w e' c' - Dw w e c' : ℝ) : ℂ) * rot ξ c' + ((Dw w e c' - Dw w e c : ℝ) : ℂ) * rot ξ c' +
        (Dw w e c : ℂ) * (rot ξ c' - rot ξ c) := by
    simp only [wcf]; push_cast; ring
  rw [e2]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul, norm_mul, norm_rot, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

/-- The sum of one wave along the losses. -/
theorem norm_sum_wave_le (w : List (Fin N)) (ξ : Fin N → ℝ) (hξ : ∀ a, a ≠ i → a ∉ w → ξ a = 0) :
    ‖∑ n ∈ Finset.range T, wcf θ r k i j x w ξ n * ((rot ξ (cum x n))⁻¹ *
      ((x n i - x n j : ℝ) : ℂ))‖ ≤ eps N k σ * ((8 * θ) ^ w.length * (w.length + 1).factorial) *
        (3 * pathA T r θ ξ i j x + 16 * r + 12 * (1 + r * ∑ a, |ξ a|) * pathK T r θ x) := by
  have hr := hp.rad
  have hθ := hp.theta
  set K := eps N k σ * ((8 * θ) ^ w.length * w.length.factorial) with hK
  have hε := eps_nonneg (N := N) (k := k) h.sigma_nonneg
  have hK0 : 0 ≤ K := by positivity
  set Ξ := ∑ a, |ξ a|
  have hΞ : 0 ≤ Ξ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h1 := norm_sum_steps_le (4 * r) ξ i j x (by positivity) (wcf θ r k i j x w ξ) T
  refine h1.trans ?_
  have h2 : ∑ n ∈ Finset.range T, ‖wcf θ r k i j x w ξ n‖ * cut (4 * r) ξ i j x n ≤
      K * (3 * pathA T r θ ξ i j x) := by
    rw [pathA, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    refine (mul_le_mul_of_nonneg_right (norm_wcf_le hp h hij hx w ξ (Finset.mem_range.1 hn).le)
      (cut_nonneg _ _ _ _ _ _)).trans (le_of_eq ?_)
    rw [om_eq]; ring
  have h3 : ‖wcf θ r k i j x w ξ T‖ ≤ K * 3 := by
    refine (norm_wcf_le hp h hij hx w ξ le_rfl).trans (mul_le_mul_of_nonneg_left ?_ hK0)
    linarith [om_le_one θ i j (cum x T)]
  have hA := pathA_nonneg (T := T) (r := r) (θ := θ) (x := x) ξ i j
  have hPK : 0 ≤ pathK T r θ x :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pathA_nonneg _ _ _
  have h4 : ∑ n ∈ Finset.range T, ‖wcf θ r k i j x w ξ (n + 1) - wcf θ r k i j x w ξ n‖ ≤
      K * (1 + 3 * (8 * θ * (w.length + 1) + Ξ) * pathK T r θ x) := by
    refine (Finset.sum_le_sum fun n hn ↦
      norm_wcf_succ_le hp h hij hx w ξ hξ (Finset.mem_range.1 hn)).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hK0
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [mul_one_div]; exact div_self_le_one _
    · exact mul_le_mul_of_nonneg_left sum_mvs_le (by positivity)
  have h5 : eps N k σ * ((8 * θ) ^ w.length * (w.length + 1).factorial) = K * (w.length + 1) := by
    rw [hK, Nat.factorial_succ]; push_cast; ring
  rw [h5]
  set l : ℝ := (w.length : ℝ)
  have hl : 0 ≤ l := by positivity
  have h6 := mul_le_mul_of_nonneg_left (add_le_add h3 h4) (show 0 ≤ 4 * r by positivity)
  refine (add_le_add h2 h6).trans ?_
  rw [show K * (3 * pathA T r θ ξ i j x) + 4 * r * (K * 3 +
    K * (1 + 3 * (8 * θ * (l + 1) + Ξ) * pathK T r θ x)) =
    K * (3 * pathA T r θ ξ i j x + 16 * r + 12 * (8 * (θ * r) * (l + 1) + r * Ξ) *
      pathK T r θ x) by ring, mul_assoc K]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  have h7 := hp.prod_le
  have h8 : 8 * (θ * r) * (l + 1) + r * Ξ ≤ (l + 1) * (1 + r * Ξ) := by
    have : 0 ≤ r * Ξ := by positivity
    nlinarith
  have h9 := mul_le_mul_of_nonneg_right h8 hPK
  have h10 : 0 ≤ l * (3 * pathA T r θ ξ i j x + 16 * r) := by positivity
  linarith

end

end

end HonestForecasters
