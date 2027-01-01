module

public import Honest.BaseSlope
public import Honest.UpperBound

/-!
# The base rule

Every expert starts with the same probability, and transfers between pairs of experts at several
rates are added. The probabilities are positive and decrease in the expert's own loss.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N : ℕ} {T K k n : ℕ} {r : ℕ → ℝ}

/-! ## The weights of the levels -/

/-- The weight of level `l`. -/
def bt (l : ℕ) : ℝ := 3 / 4 * (1 / 4) ^ l

/-- The sum of the weights up to level `l`. -/
def cc (l : ℕ) : ℝ := 1 - (1 / 4) ^ (l + 1)

theorem bt_pos (l : ℕ) : 0 < bt l := by unfold bt; positivity

theorem cc_mem (l : ℕ) : cc l ∈ Set.Icc (0 : ℝ) 1 := by
  have h : (1 / 4 : ℝ) ^ (l + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h' : (0 : ℝ) ≤ (1 / 4) ^ (l + 1) := by positivity
  unfold cc
  exact ⟨by linarith, by linarith⟩

theorem sum_cc (P : ℕ → ℝ) (K : ℕ) : ∑ l ∈ Finset.range K, cc l * (P l - P (l + 1)) + P K =
    ∑ l ∈ Finset.range K, bt l * P l + (1 / 4) ^ K * P K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have : ∑ l ∈ Finset.range K, cc l * (P l - P (l + 1)) =
      ∑ l ∈ Finset.range K, bt l * P l + (1 / 4) ^ K * P K - P K := by linarith
    rw [this, cc, bt, pow_succ]; ring

theorem sum_bt_le (K : ℕ) : ∑ l ∈ Finset.range K, bt l ≤ 1 := by
  have h := sum_cc (fun _ ↦ 1) K
  simp only [sub_self, mul_zero, Finset.sum_const_zero, mul_one] at h
  have : (0 : ℝ) ≤ (1 / 4) ^ K := by positivity
  linarith

/-- Errors that decrease with the level are absorbed. -/
theorem sum_err_le {P : ℕ → ℝ} (hP : ∀ l, 0 ≤ P l) (K : ℕ) :
    ∑ l ∈ Finset.range K, 1 / 1000 / 4 ^ l * (P l + P (l + 1)) ≤
      1 / 100 * (∑ l ∈ Finset.range K, bt l * P l + (1 / 4) ^ K * P K) := by
  have key : ∑ l ∈ Finset.range K, 1 / 1000 / 4 ^ l * (P l + P (l + 1)) ≤
      1 / 100 * ∑ l ∈ Finset.range K, bt l * P l + 1 / 200 * ((1 / 4) ^ K * P K) := by
    induction K with
    | zero => simpa using hP 0
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : 0 ≤ (1 / 4 : ℝ) ^ K * P K := mul_nonneg (by positivity) (hP K)
      have h2 : 0 ≤ (1 / 4 : ℝ) ^ K * P (K + 1) := mul_nonneg (by positivity) (hP _)
      have e : (1 : ℝ) / 1000 / 4 ^ K = 1 / 1000 * (1 / 4) ^ K := by
        rw [one_div_pow]; ring
      rw [e, bt, pow_succ]
      linarith
  have : 0 ≤ (1 / 4 : ℝ) ^ K * P K := mul_nonneg (by positivity) (hP K)
  linarith

/-- The rates of the levels. -/
structure Lev (r : ℕ → ℝ) (T K k : ℕ) : Prop where
  anti : ∀ l, r (l + 1) ≤ r l
  nonneg : ∀ l, 0 ≤ r l
  last : r K = 0
  le : r 0 ≤ 1 / 100
  tiny : ∀ l < K, Tiny (r l) (2 * r l) T (k + 1) (1 / 1000 / 4 ^ l)
  one : 1 ≤ k

theorem Lev.le' (h : Lev r T K k) (l : ℕ) : r l ≤ 1 / 100 := by
  induction l with
  | zero => exact h.le
  | succ l ih => exact (h.anti l).trans ih

theorem Lev.mem (h : Lev r T K k) (l : ℕ) : r l ∈ Set.Icc 0 (r l) ∧ r (l + 1) ∈ Set.Icc 0 (r l) :=
  ⟨⟨h.nonneg l, le_rfl⟩, ⟨h.nonneg _, h.anti l⟩⟩

/-- The transfer between `i` and `j` at level `l`. -/
def trl (r : ℕ → ℝ) (l : ℕ) (i j : Fin N) (z : Fin N → ℝ) : ℝ :=
  mq (two (r l) (r (l + 1)) i j) z - mq (two (r (l + 1)) (r l) i j) z

/-- The probabilities of the base rule. -/
def base (r : ℕ → ℝ) (K k : ℕ) (x : ℕ → Fin N → ℝ) (n : ℕ) (i : Fin N) : ℝ :=
  1 / N + ∑ l ∈ Finset.range K, cc l * ∑ j ∈ Finset.univ.erase i,
    act (avgOp k i j x (Finset.range n)) (trl r l i j) 0

theorem act_trl (R : Op N) (r : ℕ → ℝ) (l : ℕ) (i j : Fin N) (z : Fin N → ℝ) :
    act R (trl r l i j) z = act R (mq (two (r l) (r (l + 1)) i j)) z -
      act R (mq (two (r (l + 1)) (r l) i j)) z := by
  have : trl r l i j = mq (two (r l) (r (l + 1)) i j) - mq (two (r (l + 1)) (r l) i j) := rfl
  rw [this, map_sub]; rfl

theorem trl_symm (r : ℕ → ℝ) (l : ℕ) (i j : Fin N) : trl r l i j = -trl r l j i := by
  funext z
  simp only [trl, mq_cons, mq_nil, Pi.neg_apply]; ring

/-- Antisymmetric transfers do not change the sum. -/
theorem sum_antisymm (f : Fin N → Fin N → ℝ) (h : ∀ i j, f i j = -f j i) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, f i j = 0 := by
  have h1 : ∀ i, ∑ j ∈ Finset.univ.erase i, f i j = ∑ j, f i j := fun i ↦
    Finset.sum_erase _ (by linarith [h i i])
  simp only [h1]
  have h2 : ∑ i, ∑ j, f i j = -∑ i, ∑ j, f i j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ h j i
  linarith

theorem measurable_mq (J : List (ℝ × Fin N)) : Measurable (mq J) := by
  induction J with
  | nil => simp only [funext (mq_nil (N := N))]; exact measurable_const
  | cons p J ih => simp only [funext (mq_cons p J)]; exact (measurable_q p.1 p.2).mul ih

theorem measurable_base (r : ℕ → ℝ) (K k n : ℕ) (i : Fin N) :
    Measurable fun x : Losses N n ↦ base r K k (ext x) n i := by
  unfold base
  refine measurable_const.add (Finset.measurable_sum _ fun l _ ↦ measurable_const.mul
    (Finset.measurable_sum _ fun j _ ↦ ?_))
  exact (MeasOp.avgOp k i j (fun s ↦ measurable_ext s) _).measurable_act
    ((measurable_mq _).sub (measurable_mq _)) 0

section
variable [NeZero N]

theorem sum_base (r : ℕ → ℝ) (K k : ℕ) (x : ℕ → Fin N → ℝ) (n : ℕ) :
    ∑ i, base r K k x n i = 1 := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h1 : ∀ l, ∑ i, ∑ j ∈ Finset.univ.erase i,
      act (avgOp k i j x (Finset.range n)) (trl r l i j) 0 = 0 := fun l ↦ by
    refine sum_antisymm _ fun i j ↦ ?_
    rw [avgOp_comm, trl_symm, map_neg]; rfl
  simp only [base]
  rw [Finset.sum_add_distrib, Finset.sum_comm]
  simp only [← Finset.mul_sum, h1, mul_zero, Finset.sum_const_zero]
  simp [hN]

theorem sum_trl (r : ℕ → ℝ) (l : ℕ) (i : Fin N) (z : Fin N → ℝ) :
    ∑ j ∈ Finset.univ.erase i, trl r l i j z = q (r l) z i - q (r (l + 1)) z i := by
  simp only [trl]
  rw [Finset.sum_sub_distrib, sum_two, sum_two]; ring

omit [NeZero N] in
theorem q_zero_rate (z : Fin N → ℝ) (i : Fin N) : q 0 z i = 1 / N := by simp [q]

variable (h : Lev r T K k) {x : ℕ → Fin N → ℝ} (hx : ∀ s, ∀ m, x s m ∈ Set.Icc (0 : ℝ) 1)
include h hx

/-- The transfers at one level are close to their values at the cumulative losses. -/
theorem abs_act_trl_sub_le {l : ℕ} (hl : l < K) (hn : n ≤ T) {i j : Fin N} (hij : i ≠ j) :
    |act (avgOp k i j x (Finset.range n)) (trl r l i j) 0 -
      trl r l i j (∑ s ∈ Finset.range n, x s)| ≤
      4 * (1 / 1000 / 4 ^ l) * (mq (two (r l) (r (l + 1)) i j) (∑ s ∈ Finset.range n, x s) +
        mq (two (r (l + 1)) (r l) i j) (∑ s ∈ Finset.range n, x s)) := by
  obtain ⟨h1, h2⟩ := h.mem l
  have ht := h.tiny l hl
  have key : ∀ {a b : ℝ}, a ∈ Set.Icc 0 (r l) → b ∈ Set.Icc 0 (r l) →
      |act (avgOp k i j x (Finset.range n)) (mq (two a b i j)) 0 -
        mq (two a b i j) (∑ s ∈ Finset.range n, x s)| ≤
        4 * (1 / 1000 / 4 ^ l) * mq (two a b i j) (∑ s ∈ Finset.range n, x s) := by
    intro a b ha hb
    have := (dom_two (h.nonneg l) ha hb i j).act_E_le (maj_two (h.nonneg l) ha hb i j)
      zero_le_one ht le_rfl (A := Finset.range n) (by simpa using hn)
      (fun s _ ↦ isAvg_est hij (hx s)) (fun s _ ↦ hx s) 0
    rwa [zero_add, mul_one] at this
  have h3 := key h1 h2
  have h4 := key h2 h1
  rw [act_trl, trl, mul_add]
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

/-- The probabilities of the base rule are at least half of the mixture of the weights. -/
theorem le_base (hn : n ≤ T) (i : Fin N) : 1 / 2 * ∑ l ∈ Finset.range K, bt l *
    q (r l) (∑ s ∈ Finset.range n, x s) i ≤ base r K k x n i := by
  set X := ∑ s ∈ Finset.range n, x s with hX
  set P : ℕ → ℝ := fun l ↦ q (r l) X i with hP
  have hP0 : ∀ l, 0 ≤ P l := fun l ↦ (q_pos _ _ _).le
  have h1 : ∀ l ∈ Finset.range K, cc l * (P l - P (l + 1)) - 4 * (1 / 1000 / 4 ^ l *
      (P l + P (l + 1))) ≤ cc l * ∑ j ∈ Finset.univ.erase i,
        act (avgOp k i j x (Finset.range n)) (trl r l i j) 0 := by
    intro l hl
    have h2 := Finset.sum_le_sum fun j (hj : j ∈ Finset.univ.erase i) ↦
      (abs_le.1 (abs_act_trl_sub_le h hx (Finset.mem_range.1 hl) hn
        (Finset.ne_of_mem_erase hj).symm)).1
    rw [Finset.sum_sub_distrib, sum_trl, Finset.sum_neg_distrib, ← Finset.mul_sum,
      Finset.sum_add_distrib, sum_two, sum_two, ← hX] at h2
    have h3 : P l * (1 - P (l + 1)) + P (l + 1) * (1 - P l) ≤ P l + P (l + 1) := by
      have := mul_nonneg (hP0 l) (hP0 (l + 1)); linarith
    have h4 : (0 : ℝ) ≤ 4 * (1 / 1000 / 4 ^ l) := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    have h6 := cc_mem l
    have h7 : 0 ≤ 4 * (1 / 1000 / 4 ^ l) * (P l + P (l + 1)) :=
      mul_nonneg h4 (add_nonneg (hP0 _) (hP0 _))
    have h8 : P l - P (l + 1) - 4 * (1 / 1000 / 4 ^ l) * (P l + P (l + 1)) ≤
        ∑ j ∈ Finset.univ.erase i, act (avgOp k i j x (Finset.range n)) (trl r l i j) 0 := by
      simp only [hP] at h5 ⊢; linarith
    have h9 := mul_le_mul_of_nonneg_left h8 h6.1
    have h10 := mul_le_mul_of_nonneg_right h6.2 h7
    linarith
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
  have h3 := sum_err_le hP0 K
  have h4 := sum_cc P K
  have h5 : P K = 1 / N := by simp only [hP, h.last, q_zero_rate]
  have h6 : 0 ≤ (1 / 4 : ℝ) ^ K * P K := mul_nonneg (by positivity) (hP0 K)
  have h7 : 0 ≤ ∑ l ∈ Finset.range K, bt l * P l :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (bt_pos l).le (hP0 l)
  rw [base, ← h5]
  linarith

/-! ## The slopes -/

omit [NeZero N] h hx in
/-- The slope of the base rule in the loss of expert `i` in round `s`. -/
def bslope (r : ℕ → ℝ) (K k : ℕ) (x : ℕ → Fin N → ℝ) (n s : ℕ) (i : Fin N) : ℝ :=
  ∑ l ∈ Finset.range K, cc l * ∑ j ∈ Finset.univ.erase i,
    act (slopeOp k i j i x ((Finset.range n).erase s)) (trl r l i j) 0

omit [NeZero N] h hx in
theorem base_update (r : ℕ → ℝ) (K k : ℕ) (x : ℕ → Fin N → ℝ) {n s : ℕ} (hs : s < n) (i : Fin N)
    (y : ℝ) : base r K k (Function.update x s (Function.update (x s) i y)) n i =
      base r K k x n i + bslope r K k x n s i * (y - x s i) := by
  have e : ∀ l, ∀ j ∈ Finset.univ.erase i,
      act (avgOp k i j (Function.update x s (Function.update (x s) i y)) (Finset.range n))
        (trl r l i j) 0 = act (avgOp k i j x (Finset.range n)) (trl r l i j) 0 +
        (y - x s i) * act (slopeOp k i j i x ((Finset.range n).erase s)) (trl r l i j) 0 := by
    intro l j hj
    rw [avgOp_update k (Or.inl rfl) (Finset.ne_of_mem_erase hj).symm x (Finset.mem_range.2 hs),
      map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
  simp only [base, bslope]
  rw [add_assoc, Finset.sum_mul, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_congr rfl (e l), Finset.sum_add_distrib, ← Finset.mul_sum]; ring

omit [NeZero N] h hx in
theorem bslope_congr (r : ℕ → ℝ) (K k : ℕ) {x x' : ℕ → Fin N → ℝ} {n s : ℕ}
    (hs : ∀ u, u ≠ s → x' u = x u) (i : Fin N) : bslope r K k x' n s i = bslope r K k x n s i := by
  simp only [bslope]
  refine Finset.sum_congr rfl fun l _ ↦ congrArg (fun S ↦ cc l * S) ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have e := slopeOp_congr k i j i (A := (Finset.range n).erase s) (x := x') (x' := x)
    fun u hu ↦ hs u (Finset.ne_of_mem_erase hu)
  exact congrArg (fun R ↦ act R (trl r l i j) 0) e

omit h hx in
theorem D_q_own (a : ℝ) (i : Fin N) (z : Fin N → ℝ) :
    D (bv i 1) (fun z ↦ q a z i) z = -ownd a i z := by
  have h1 := congrFun (D_q_self (η := a) i) z
  beta_reduce at h1
  rw [h1, pr, Finset.sum_product, Finset.sum_singleton]
  dsimp only
  rw [← Finset.mul_sum, sum_erase_q, ownd]
  ring

omit h hx in
theorem differentiable_trl (r : ℕ → ℝ) (l : ℕ) (i j : Fin N) : Differentiable ℝ (trl r l i j) :=
  (differentiable_mq _).sub (differentiable_mq _)

omit h hx in
theorem D_trl (r : ℕ → ℝ) (l : ℕ) (i j : Fin N) (v : Fin N → ℝ) : D v (trl r l i j) =
    D v (mq (two (r l) (r (l + 1)) i j)) - D v (mq (two (r (l + 1)) (r l) i j)) := by
  funext z
  change fderiv ℝ (fun z ↦ mq _ z - mq _ z) z v = _
  rw [fderiv_fun_sub (differentiable_mq _ z) (differentiable_mq _ z)]; rfl

omit h hx in
theorem sum_D_trl (r : ℕ → ℝ) (l : ℕ) (i : Fin N) (z : Fin N → ℝ) :
    ∑ j ∈ Finset.univ.erase i, D (bv i 1) (trl r l i j) z =
      -(ownd (r l) i z - ownd (r (l + 1)) i z) := by
  have h1 : (fun z ↦ ∑ j ∈ Finset.univ.erase i, trl r l i j z) =
      fun z ↦ q (r l) z i - q (r (l + 1)) z i := funext fun z ↦ sum_trl r l i z
  have h2 : D (bv i 1) (fun z ↦ ∑ j ∈ Finset.univ.erase i, trl r l i j z) z =
      ∑ j ∈ Finset.univ.erase i, D (bv i 1) (trl r l i j) z := by
    simp only [D]
    rw [fderiv_fun_sum fun j _ ↦ differentiable_trl r l i j z]
    simp
  rw [← h2, h1, D, fderiv_fun_sub (differentiable_q i z) (differentiable_q i z)]
  change D (bv i 1) (fun z ↦ q (r l) z i) z - D (bv i 1) (fun z ↦ q (r (l + 1)) z i) z = _
  rw [D_q_own, D_q_own]; ring

/-- The base rule decreases in the expert's own loss. -/
theorem bslope_le {s : ℕ} (hn : n ≤ T) (i : Fin N) :
    bslope r K k x n s i ≤ -(1 / 4) * ∑ l ∈ Finset.range K, bt l *
      ownd (r l) i (∑ u ∈ (Finset.range n).erase s, x u) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  set A := (Finset.range n).erase s with hA
  have hAT : A.card ≤ T := (Finset.card_erase_le).trans (by simpa using hn)
  set X := ∑ u ∈ A, x u with hX
  set L : ℕ → Op N := fun s ↦ Lop (1 / N) (x s)
  set B : Fin N → ℕ → Op N := fun j s ↦ est i j (x s)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := h.one; omega⟩
  have hB : ∀ j ∈ Finset.univ.erase i, ∀ u, IsAvg (B j u) (x u) := fun j hj u ↦
    isAvg_est (Finset.ne_of_mem_erase hj).symm (hx u)
  have hd := differentiable_trl (N := N) r
  -- the first part, as one function
  let Ψ : (Fin N → ℝ) → ℝ := fun z ↦ ∑ l ∈ Finset.range K, cc l * ∑ j ∈ Finset.univ.erase i,
    act (E L (B j) A (k' + 1)) (trl r l i j) z
  have hΨd : Differentiable ℝ Ψ := Differentiable.fun_sum fun l _ ↦
    (Differentiable.fun_sum fun j _ ↦ differentiable_act _ (hd l i j)).const_mul _
  have hDΨ : ∀ z, D (bv i 1) Ψ z = ∑ l ∈ Finset.range K, cc l * ∑ j ∈ Finset.univ.erase i,
      act (E L (B j) A (k' + 1)) (D (bv i 1) (trl r l i j)) z := by
    intro z
    simp only [D, Ψ]
    rw [fderiv_fun_sum fun l _ ↦ ((Differentiable.fun_sum fun j _ ↦
      differentiable_act _ (hd l i j)).const_mul _) z]
    simp only [FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [fderiv_const_mul ((Differentiable.fun_sum fun j _ ↦
      differentiable_act _ (hd l i j)) z), fderiv_fun_sum fun j _ ↦
        differentiable_act _ (hd l i j) z]
    simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact congrFun (D_act (E L (B j) A (k' + 1)) (hd l i j) (bv i 1)) z
  obtain ⟨t, ht, h1⟩ := exists_line hΨd (bv i 1) 0 (a := (1 / N : ℝ)) (by positivity)
  have ht1 : t ≤ 1 := ht.2.le.trans (by rw [div_le_one (by linarith)]; exact hN)
  set Y := X + t • (bv i 1 : Fin N → ℝ) with hY
  have hv1 : ∀ m, (t • (bv i 1 : Fin N → ℝ)) m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ by
    have := bv_mem i m
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_nonneg ht.1.le this.1, by nlinarith [this.1, this.2, ht.1]⟩
  set P : ℕ → ℝ := fun l ↦ ownd (r l) i Y with hP
  have hmo : ∀ l, Maj (r l) (ownd (r l) i) := fun l ↦
    maj_ownd (N := N) (h.nonneg l) (h.mem l).1 i
  have hP0 : ∀ l, 0 ≤ P l := fun l ↦ (hmo l).nonneg Y
  have hexp : ∀ l, Real.exp (3 * r l) ≤ 11 / 10 := fun l ↦
    exp_le_of_le (by norm_num) (by linarith [h.le' l])
  have hexp9 : ∀ l, Real.exp (9 * r l) ≤ 11 / 10 := fun l ↦
    exp_le_of_le (by norm_num) (by linarith [h.le' l])
  -- bounds for one level and one partner
  have hdm : ∀ l < K, ∀ j ∈ Finset.univ.erase i, ∀ {a b : ℝ}, a ∈ Set.Icc 0 (r l) →
      b ∈ Set.Icc 0 (r l) →
      |act (E L (B j) A (k' + 1)) (D (bv i 1) (mq (two a b i j))) (0 + t • bv i 1) -
        D (bv i 1) (mq (two a b i j)) Y| ≤ 4 * (1 / 1000 / 4 ^ l) * dtwo a b i j Y ∧
      |act (U L (B j) A (k' + 1)) (mq (two a b i j)) (0 + (3 : ℝ) • bv i 1) -
        act (U L (B j) A (k' + 1)) (mq (two a b i j)) 0| ≤
          3 * (2 * (1 / 1000 / 4 ^ l) * dtwo a b i j Y) := by
    intro l hl j hj a b ha hb
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    have hD := dom_dtwo (h.nonneg l) ha hb hij
    have hM := maj_dtwo (h.nonneg l) ha hb i j
    have ht := h.tiny l hl
    constructor
    · have := hD.act_E_le hM zero_le_one ht (k := k') (by omega) hAT (fun s _ ↦ hB j hj s)
        (fun s _ ↦ hx s) (0 + t • bv i 1)
      rwa [show 0 + t • (bv i 1 : Fin N → ℝ) + ∑ s ∈ A, x s = Y by rw [hY, hX]; abel,
        mul_one] at this
    · obtain ⟨t', ht', h2⟩ := exists_line (differentiable_act (U L (B j) A (k' + 1))
        (differentiable_mq (two a b i j))) (bv i 1) 0 (a := 3) (by norm_num)
      rw [h2, D_act _ (differentiable_mq _), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have h3 := hD.act_U_le hM zero_le_one ht hAT (fun s _ ↦ hB j hj s) (fun s _ ↦ hx s)
        (m := k' + 1) (by omega) (0 + t' • bv i 1)
      refine h3.trans ?_
      have h4 : dtwo a b i j (0 + t' • bv i 1 + ∑ s ∈ A, x s) ≤ 11 / 10 * dtwo a b i j X := by
        rw [show 0 + t' • (bv i 1 : Fin N → ℝ) + ∑ s ∈ A, x s = X + t' • bv i 1 by rw [hX]; abel]
        refine (hM.up X _ fun m ↦ ?_).trans (mul_le_mul_of_nonneg_right (hexp9 l) (hM.nonneg _))
        have := bv_mem i m
        simp only [Pi.smul_apply, smul_eq_mul]
        exact ⟨mul_nonneg ht'.1.le this.1, by nlinarith [this.1, this.2, ht'.1, ht'.2]⟩
      have h5 : dtwo a b i j X ≤ 11 / 10 * dtwo a b i j Y :=
        (hM.down X _ hv1).trans (mul_le_mul_of_nonneg_right (hexp l) (hM.nonneg _))
      have h6 : (1 / 1000 / 4 ^ l : ℝ) ^ (k' + 1) ≤ 1 / 1000 / 4 ^ l :=
        pow_le_of_le_one ht.sigma_nonneg (ht.le.trans (by norm_num)) (by omega)
      have h7 := hM.nonneg Y
      have h8 : dtwo a b i j (0 + t' • bv i 1 + ∑ s ∈ A, x s) ≤ 121 / 100 * dtwo a b i j Y := by
        linarith
      calc _ ≤ 101 / 100 * 1 * (1 / 1000 / 4 ^ l : ℝ) * (121 / 100 * dtwo a b i j Y) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h6 (by norm_num)) h8 (hM.nonneg _)
              (mul_nonneg (by norm_num) ht.sigma_nonneg)
        _ ≤ _ := by
          have := mul_nonneg ht.sigma_nonneg h7
          linarith
  -- one level
  have hlev : ∀ l ∈ Finset.range K, cc l * ∑ j ∈ Finset.univ.erase i,
      act (E L (B j) A (k' + 1)) (D (bv i 1) (trl r l i j)) (0 + t • bv i 1) +
      1 / 3 * (cc l * ∑ j ∈ Finset.univ.erase i,
        (act (U L (B j) A (k' + 1)) (trl r l i j) (0 + (3 : ℝ) • bv i 1) -
          act (U L (B j) A (k' + 1)) (trl r l i j) 0)) ≤
      -(cc l * (P l - P (l + 1))) + 6 * (1 / 1000 / 4 ^ l * (P l + P (l + 1))) := by
    intro l hl
    have hl' := Finset.mem_range.1 hl
    obtain ⟨hm1, hm2⟩ := h.mem l
    have h2 : ∀ j ∈ Finset.univ.erase i,
        act (E L (B j) A (k' + 1)) (D (bv i 1) (trl r l i j)) (0 + t • bv i 1) +
        1 / 3 * (act (U L (B j) A (k' + 1)) (trl r l i j) (0 + (3 : ℝ) • bv i 1) -
          act (U L (B j) A (k' + 1)) (trl r l i j) 0) ≤
        D (bv i 1) (trl r l i j) Y + 6 * (1 / 1000 / 4 ^ l) *
          (dtwo (r l) (r (l + 1)) i j Y + dtwo (r (l + 1)) (r l) i j Y) := by
      intro j hj
      obtain ⟨a1, a2⟩ := hdm l hl' j hj hm1 hm2
      obtain ⟨b1, b2⟩ := hdm l hl' j hj hm2 hm1
      rw [abs_le] at a1 a2 b1 b2
      rw [D_trl, map_sub, act_trl, act_trl]
      simp only [Pi.sub_apply]
      linarith [a1.2, a2.2, b1.1, b2.1]
    have h3 := Finset.sum_le_sum h2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_D_trl, sum_dtwo] at h3
    have h4 := cc_mem l
    have h5 := mul_le_mul_of_nonneg_left h3 h4.1
    have h6 : 0 ≤ 6 * (1 / 1000 / 4 ^ l) * (P l + P (l + 1)) :=
      mul_nonneg (by positivity) (add_nonneg (hP0 _) (hP0 _))
    have h7 := mul_le_mul_of_nonneg_right h4.2 h6
    simp only [hP] at h7 ⊢
    linarith
  have h2 := Finset.sum_le_sum hlev
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← hDΨ] at h2
  have e1 : bslope r K (k' + 1) x n s i = D (bv i 1) Ψ (0 + t • bv i 1) +
      1 / 3 * ∑ l ∈ Finset.range K, cc l * ∑ j ∈ Finset.univ.erase i,
        (act (U L (B j) A (k' + 1)) (trl r l i j) (0 + (3 : ℝ) • bv i 1) -
          act (U L (B j) A (k' + 1)) (trl r l i j) 0) := by
    have e2 : D (bv i 1) Ψ (0 + t • bv i 1) =
        1 / (1 / N : ℝ) * (Ψ (0 + (1 / N : ℝ) • bv i 1) - Ψ 0) := by
      rw [h1]; field_simp
    rw [e2, bslope]
    simp only [act_slopeOp, Ψ]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  rw [e1]
  have h3 := sum_err_le hP0 K
  have h4 := sum_cc P K
  have h5 : P K = 0 := by simp only [hP, h.last, ownd, zero_mul]
  rw [h5, mul_zero, add_zero, add_zero] at h4
  rw [h5, mul_zero, add_zero] at h3
  have h6 : ∑ l ∈ Finset.range K, bt l * ownd (r l) i X ≤
      11 / 10 * ∑ l ∈ Finset.range K, bt l * P l := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have h7 : ownd (r l) i X ≤ 11 / 10 * P l :=
      ((hmo l).down X _ hv1).trans (mul_le_mul_of_nonneg_right (hexp l) (hP0 l))
    have := mul_le_mul_of_nonneg_left h7 (bt_pos l).le
    linarith
  have h7 : 0 ≤ ∑ l ∈ Finset.range K, bt l * P l :=
    Finset.sum_nonneg fun l _ ↦ mul_nonneg (bt_pos l).le (hP0 l)
  linarith

end

end HonestForecasters
