module

public import Honest.Base
public import Honest.Field

/-!
# The regret of the base rule

The base rule is compared with the mixture of the corrected weights without estimates.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N : ℕ} {T L k n : ℕ} {r : ℕ → ℝ}

/-- Sums over ordered pairs do not change when the pairs are reversed. -/
theorem sum_swap (f : Fin N → Fin N → ℝ) : ∑ i, ∑ j ∈ Finset.univ.erase i, f i j =
    ∑ i, ∑ j ∈ Finset.univ.erase i, f j i := by
  have h : ∀ f : Fin N → Fin N → ℝ, ∑ i, ∑ j ∈ Finset.univ.erase i, f i j =
      ∑ i, ∑ j, f i j - ∑ i, f i i := fun f ↦ by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  rw [h, h, Finset.sum_comm]

theorem sum_antisymm_mul (f : Fin N → Fin N → ℝ) (h : ∀ i j, f i j = -f j i) (y : Fin N → ℝ) :
    ∑ i, (∑ j ∈ Finset.univ.erase i, f i j) * y i =
      1 / 2 * ∑ i, ∑ j ∈ Finset.univ.erase i, f i j * (y i - y j) := by
  have h1 := sum_swap fun i j ↦ f i j * y i
  have h2 : ∑ i, ∑ j ∈ Finset.univ.erase i, f j i * y j =
      -∑ i, ∑ j ∈ Finset.univ.erase i, f i j * y j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [h j i]; ring
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  linarith

section
variable [NeZero N] {x : ℕ → Fin N → ℝ}

omit [NeZero N] in
theorem act_fun_sum {ι : Type*} (R : Op N) (s : Finset ι) (f : ι → (Fin N → ℝ) → ℝ)
    (z : Fin N → ℝ) : act R (fun z ↦ ∑ i ∈ s, f i z) z = ∑ i ∈ s, act R (f i) z := by
  have : (fun z ↦ ∑ i ∈ s, f i z) = ∑ i ∈ s, f i := by funext z; rw [Finset.sum_apply]
  rw [this, map_sum, Finset.sum_apply]

/-- The base rule and the mixture differ by the error field. -/
theorem base_eq (hr : r (L + 1) = 0) (x : ℕ → Fin N → ℝ) (n : ℕ) (i : Fin N) :
    base r (L + 1) k x n i = ∑ l ∈ Finset.range (L + 1), bt l * wH (r l) k x (Finset.range n) i +
      (1 / 4) ^ (L + 1) * (1 / N) + ∑ l ∈ Finset.range (L + 1), cc l *
        ∑ j ∈ Finset.univ.erase i, act (fld k i j x n) (trl r l i j) 0 := by
  set EH := E (fun s ↦ Lop (1 / N) (x s)) (fun s ↦ sh (x s) 1) (Finset.range n) (k + 1) with hEH
  set P : ℕ → ℝ := fun l ↦ wH (r l) k x (Finset.range n) i with hP
  have h1 : ∀ l, ∑ j ∈ Finset.univ.erase i, act EH (trl r l i j) 0 = P l - P (l + 1) := by
    intro l
    rw [← act_fun_sum]
    have : (fun z ↦ ∑ j ∈ Finset.univ.erase i, trl r l i j z) =
        (fun z ↦ q (r l) z i) - fun z ↦ q (r (l + 1)) z i := funext fun z ↦ sum_trl r l i z
    rw [this, map_sub]; rfl
  have h2 : P (L + 1) = 1 / N := by
    have h3 : (fun z : Fin N → ℝ ↦ q (r (L + 1)) z i) = fun z ↦ (1 / N : ℝ) * (fun _ ↦ 1) z := by
      funext z; rw [hr, q_zero_rate, mul_one]
    simp only [hP, wH]
    rw [h3, act_smul_fun, act_E_one, mul_one]
  have h3 := sum_cc P (L + 1)
  rw [h2] at h3
  have h4 : ∀ l, ∑ j ∈ Finset.univ.erase i, act (avgOp k i j x (Finset.range n)) (trl r l i j) 0 =
      (P l - P (l + 1)) + ∑ j ∈ Finset.univ.erase i, act (fld k i j x n) (trl r l i j) 0 := by
    intro l
    rw [← h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fld, map_sub, LinearMap.sub_apply, Pi.sub_apply]; ring
  rw [base]
  simp only [h4, mul_add, Finset.sum_add_distrib]
  linarith

omit [NeZero N] in
theorem fld_symm (i j : Fin N) (x : ℕ → Fin N → ℝ) (n : ℕ) : fld k i j x n = fld k j i x n := by
  rw [fld, fld, avgOp_comm]

omit [NeZero N] in
theorem act_fld_antisymm (l : ℕ) (x : ℕ → Fin N → ℝ) (n : ℕ) (i j : Fin N) :
    act (fld k i j x n) (trl r l i j) 0 = -act (fld k j i x n) (trl r l j i) 0 := by
  rw [fld_symm, trl_symm, map_neg]; rfl

theorem act_fld_eq {l : ℕ} (hr : r l = 2 * r (l + 1)) (i j : Fin N) (x : ℕ → Fin N → ℝ) (n : ℕ) :
    act (fld k i j x n) (trl r l i j) 0 = efld (r (l + 1)) k i j x n (cum x n) := by
  have := Dw_efld (r (l + 1)) k i j x n [] (cum x n)
  rw [sub_self] at this
  simp only [Dw] at this
  have e : (trl r l i j : (Fin N → ℝ) → ℝ) = trf (r (l + 1)) i j := by
    funext z; rw [trl, trf, hr]
  rw [this, e]

variable (h : Lev r T (L + 1) k) (hx : ∀ s, ∀ m, x s m ∈ Set.Icc (0 : ℝ) 1)
include h hx

/-- The last level changes little. -/
theorem last_level_le (hn : n ≤ T) : ∑ i, (∑ j ∈ Finset.univ.erase i,
    act (fld k i j x n) (trl r L i j) 0) * x n i ≤ 5 * (1 / 1000 / 4 ^ L) := by
  set X := ∑ s ∈ Finset.range n, x s with hX
  set σ : ℝ := 1 / 1000 / 4 ^ L with hσ
  have ht := h.tiny L (Nat.lt_succ_self L)
  obtain ⟨m1, m2⟩ := h.mem L
  have hσ0 := ht.sigma_nonneg
  have h0 : ∀ i j, 0 ≤ mq (two (r L) (r (L + 1)) i j) X + mq (two (r (L + 1)) (r L) i j) X :=
    fun i j ↦ add_nonneg (mq_pos _ _).le (mq_pos _ _).le
  have h1 : ∀ i, ∀ j ∈ Finset.univ.erase i, |act (fld k i j x n) (trl r L i j) 0| ≤
      101 / 50 * σ * (mq (two (r L) (r (L + 1)) i j) X + mq (two (r (L + 1)) (r L) i j) X) := by
    intro i j hj
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have key : ∀ {a b : ℝ}, a ∈ Set.Icc 0 (r L) → b ∈ Set.Icc 0 (r L) →
        |act (fld k i j x n) (mq (two a b i j)) 0| ≤ 101 / 50 * σ * mq (two a b i j) X := by
      intro a b ha hb
      have h2 := (dom_two (h.nonneg L) ha hb i j).act_E_sub_le (maj_two (h.nonneg L) ha hb i j)
        zero_le_one ht le_rfl (A := Finset.range n) (by simpa using hn)
        (P := fun s ↦ est i j (x s)) (Q := fun s ↦ sh (x s) 1)
        (fun s _ ↦ isAvg_est hij (hx s)) (fun s _ ↦ isAvg_sh (hx s)) (fun s _ ↦ hx s) 0
      rw [zero_add, ← hX, mul_one] at h2
      rw [fld, map_sub, LinearMap.sub_apply, Pi.sub_apply]
      refine h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (succ_mul_pow_le hσ0 ht.le k) (by norm_num)) (mq_pos _ _).le)
    rw [act_trl]
    have h3 := key m1 m2
    have h4 := key m2 m1
    refine (abs_sub _ _).trans ?_
    linarith
  have h2 : ∀ i, (∑ j ∈ Finset.univ.erase i, act (fld k i j x n) (trl r L i j) 0) * x n i ≤
      101 / 50 * σ * (q (r L) X i + q (r (L + 1)) X i) := by
    intro i
    have h3 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (h1 i))
    rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_two, sum_two] at h3
    have h4 := mul_pos (q_pos (r L) X i) (q_pos (r (L + 1)) X i)
    have h5 : 101 / 50 * σ * (q (r L) X i * (1 - q (r (L + 1)) X i) +
        q (r (L + 1)) X i * (1 - q (r L) X i)) ≤
        101 / 50 * σ * (q (r L) X i + q (r (L + 1)) X i) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (hx n i).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hx n i).2).trans (h3.trans h5)
  refine (Finset.sum_le_sum fun i _ ↦ h2 i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_q, sum_q]
  linarith

/-- The regret of the base rule, up to the error of the levels before the last. -/
theorem base_regret_le (hL : (T : ℝ) ≤ 4 ^ L) (hh : ∀ l < L, r l = 2 * r (l + 1))
    (hs : ∀ l < L + 1, Small (r l) T (k + 1)) (j₀ : Fin N) :
    ∑ n ∈ Finset.range T, ∑ i, base r (L + 1) k x n i * x n i ≤
      ∑ n ∈ Finset.range T, x n j₀ + 2 +
      ∑ l ∈ Finset.range (L + 1), bt l * ((Real.log N + 1) / r l + 3 * r l * T) +
      ∑ l ∈ Finset.range L, 1 / 2 * cc l * ∑ i, ∑ j ∈ Finset.univ.erase i,
        ∑ n ∈ Finset.range T, efld (r (l + 1)) k i j x n (cum x n) * (x n i - x n j) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  set M := ∑ n ∈ Finset.range T, x n j₀ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun n _ ↦ (hx n j₀).1
  -- the mixture
  have h1 : ∀ l ∈ Finset.range (L + 1), bt l * ∑ n ∈ Finset.range T,
      ∑ i, wH (r l) k x (Finset.range n) i * x n i ≤
        bt l * M + bt l * ((Real.log N + 1) / r l + 3 * r l * T) := by
    intro l hl
    have h2 := hs l (Finset.mem_range.1 hl)
    have h3 := sum_wH_loss_le h2 hx j₀
    have h4 : (k + 1 : ℝ) * (1 / 50) ^ (k + 1) ≤ 1 / 50 :=
      succ_mul_pow_le (by norm_num) le_rfl k
    have hrl := h2.pos
    have h5 : 1 / (2 * r l) * ((k + 1 : ℝ) * (1 / 50) ^ (k + 1)) ≤ 1 / (2 * r l) * (1 / 50) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    have h6 : 1 / (98 * r l) + 1 / (2 * r l) * (1 / 50) ≤ 1 / r l := by
      have e1 : 1 / (98 * r l) + 1 / (2 * r l) * (1 / 50) = (1 / 98 + 1 / 100) * (1 / r l) := by
        field_simp; norm_num
      rw [e1]
      exact mul_le_of_le_one_left (by positivity) (by norm_num)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (bt_pos l).le
    simp only [mul_comm (wH _ _ _ _ _)]
    rw [add_div]
    linarith
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h2
  have h3 := mul_le_mul_of_nonneg_right (sum_bt_le (L + 1)) hM0
  -- the errors
  have h4 : ∀ l ∈ Finset.range L, cc l * ∑ n ∈ Finset.range T, ∑ i,
      (∑ j ∈ Finset.univ.erase i, act (fld k i j x n) (trl r l i j) 0) * x n i =
      1 / 2 * cc l * ∑ i, ∑ j ∈ Finset.univ.erase i,
        ∑ n ∈ Finset.range T, efld (r (l + 1)) k i j x n (cum x n) * (x n i - x n j) := by
    intro l hl
    have e1 : ∀ n, ∑ i, (∑ j ∈ Finset.univ.erase i, act (fld k i j x n) (trl r l i j) 0) * x n i =
        1 / 2 * ∑ i, ∑ j ∈ Finset.univ.erase i,
          efld (r (l + 1)) k i j x n (cum x n) * (x n i - x n j) := by
      intro n
      rw [sum_antisymm_mul _ (act_fld_antisymm l x n)]
      simp only [act_fld_eq (hh l (Finset.mem_range.1 hl))]
    simp only [e1]
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
    ring
  have h5 : cc L * ∑ n ∈ Finset.range T, ∑ i,
      (∑ j ∈ Finset.univ.erase i, act (fld k i j x n) (trl r L i j) 0) * x n i ≤ 1 := by
    have h6 : ∑ n ∈ Finset.range T, ∑ i,
        (∑ j ∈ Finset.univ.erase i, act (fld k i j x n) (trl r L i j) 0) * x n i ≤ 1 := by
      refine (Finset.sum_le_sum fun n hn ↦ last_level_le h hx (Finset.mem_range.1 hn).le).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have h7 : (T : ℝ) * (5 * (1 / 1000 / 4 ^ L)) = 5 / 1000 * (T / 4 ^ L) := by ring
      rw [h7]
      have h8 : (T : ℝ) / 4 ^ L ≤ 1 := (div_le_one (by positivity)).2 hL
      linarith
    have h7 := cc_mem L
    exact (mul_le_mul_of_nonneg_left h6 h7.1).trans (by linarith [h7.2])
  -- the constant part
  have h6 : ∑ n ∈ Finset.range T, ∑ i, (1 / 4 : ℝ) ^ (L + 1) * (1 / N) * x n i ≤ 1 := by
    have h7 : ∀ n ∈ Finset.range T, ∑ i, (1 / 4 : ℝ) ^ (L + 1) * (1 / N) * x n i ≤
        (1 / 4) ^ (L + 1) := by
      intro n _
      rw [← Finset.mul_sum]
      have h8 : ∑ i, x n i ≤ N := by
        refine (Finset.sum_le_sum fun i _ ↦ (hx n i).2).trans ?_
        simp
      calc _ ≤ (1 / 4 : ℝ) ^ (L + 1) * (1 / N) * N := mul_le_mul_of_nonneg_left h8 (by positivity)
        _ = _ := by field_simp
    refine (Finset.sum_le_sum h7).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ, one_div_pow]
    have h8 : (T : ℝ) / 4 ^ L ≤ 1 := (div_le_one (by positivity)).2 hL
    calc (T : ℝ) * (1 / 4 ^ L * (1 / 4)) = 1 / 4 * (T / 4 ^ L) := by ring
      _ ≤ 1 := by linarith
  have e : ∑ n ∈ Finset.range T, ∑ i, base r (L + 1) k x n i * x n i =
      ∑ l ∈ Finset.range (L + 1), bt l * ∑ n ∈ Finset.range T,
        ∑ i, wH (r l) k x (Finset.range n) i * x n i +
      ∑ n ∈ Finset.range T, ∑ i, (1 / 4 : ℝ) ^ (L + 1) * (1 / N) * x n i +
      ∑ l ∈ Finset.range (L + 1), cc l * ∑ n ∈ Finset.range T, ∑ i,
        (∑ j ∈ Finset.univ.erase i, act (fld k i j x n) (trl r l i j) 0) * x n i := by
    simp only [base_eq h.last, add_mul, Finset.sum_add_distrib]
    congr 1
    · congr 1
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_congr rfl fun n _ ↦ Finset.sum_comm, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    · rw [Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _]
      rw [Finset.sum_congr rfl fun n _ ↦ Finset.sum_comm, Finset.sum_comm]
      simp only [Finset.mul_sum (Finset.range T)]
      refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [e, Finset.sum_range_succ (fun l ↦ cc l * _), Finset.sum_congr rfl h4]
  linarith

end

end HonestForecasters
