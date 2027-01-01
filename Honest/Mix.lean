module

public import Honest.BaseRegret
public import Honest.Extra

/-!
# The mechanism with extra transfers

The extra transfers keep the base rule honest, and their gain pays for its error.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N : ℕ} {T L k n : ℕ} {r R σ α : ℕ → ℝ} {δ : ℝ}

/-- The base rule with extra transfers at all levels before the last. -/
def full (r : ℕ → ℝ) (α : ℕ → ℝ) (L k : ℕ)
    (X : ∀ (l : Fin L) (i j : Fin N), Xfer T k (R l) (r (l + 1)) (σ l) δ i j)
    (x : ℕ → Fin N → ℝ) (n : ℕ) (i : Fin N) : ℝ :=
  base r (L + 1) k x n i - ∑ l : Fin L, α l * ∑ j ∈ Finset.univ.erase i,
    ((X l i j).W n x - (X l j i).W n x)

theorem om_symm (θ : ℝ) (i j : Fin N) (z : Fin N → ℝ) : om θ i j z = om θ j i z := by
  simp [mq, mul_comm]

theorem cum_update_zero (x : ℕ → Fin N → ℝ) {n s : ℕ} (hs : s < n) :
    cum (Function.update x s 0) n = ∑ u ∈ (Finset.range n).erase s, x u := by
  rw [cum, ← Finset.add_sum_erase _ _ (Finset.mem_range.2 hs), Function.update_self, zero_add]
  exact Finset.sum_congr rfl fun u hu ↦ Function.update_of_ne (Finset.ne_of_mem_erase hu) _ _

/-- The parameters of the mechanism. -/
structure Par (N T L k : ℕ) (r R σ α : ℕ → ℝ) : Prop where
  lev : Lev r T (L + 1) k
  two : 2 ≤ N
  pos : 0 < r 0
  half : ∀ l < L, r l = 2 * r (l + 1)
  rad : ∀ l < L, 0 < R l
  weight : ∀ l < L, 0 ≤ α l
  small : ∀ l < L, 60 * α l ≤ bt (l + 1)
  small' : ∀ l < L, 160 * α l ≤ bt (l + 1) * r (l + 1) * R l

section
variable [NeZero N] {x : ℕ → Fin N → ℝ}
  (X : ∀ (l : Fin L) (i j : Fin N), Xfer T k (R l) (r (l + 1)) (σ l) δ i j)

theorem sum_om (θ : ℝ) (i : Fin N) (z : Fin N → ℝ) :
    ∑ j ∈ Finset.univ.erase i, om θ i j z = q θ z i * (1 - q θ z i) := sum_two θ θ i z

omit [NeZero N] in
theorem sum_full_extra (x : ℕ → Fin N → ℝ) (n : ℕ) (y : Fin N → ℝ) :
    ∑ i, (∑ l : Fin L, α l * ∑ j ∈ Finset.univ.erase i,
      ((X l i j).W n x - (X l j i).W n x)) * y i =
      ∑ l : Fin L, α l * ∑ i, ∑ j ∈ Finset.univ.erase i, (X l i j).W n x * (y i - y j) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  have h1 := sum_swap fun i j ↦ (X l j i).W n x * y i
  simp only [Finset.sum_mul, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [h1]

theorem sum_full (x : ℕ → Fin N → ℝ) (n : ℕ) : ∑ i, full r α L k X x n i = 1 := by
  have h := sum_full_extra (α := α) X x n fun _ ↦ 1
  simp only [mul_one, sub_self, mul_zero, Finset.sum_const_zero] at h
  simp only [full]
  rw [Finset.sum_sub_distrib, h, sum_base, sub_zero]

theorem full_nonneg (h : Par N T L k r R σ α) (hx : ∀ s m, x s m ∈ Set.Icc (0 : ℝ) 1) (hn : n ≤ T)
    (i : Fin N) : 0 ≤ full r α L k X x n i := by
  have h1 := le_base h.lev hx hn i
  set Y := ∑ s ∈ Finset.range n, x s with hY
  have h2 : ∀ l : Fin L, α l * ∑ j ∈ Finset.univ.erase i,
      ((X l i j).W n x - (X l j i).W n x) ≤ 1 / 2 * (bt (l + 1) * q (r (l + 1)) Y i) := by
    intro l
    have ha := h.weight l l.2
    have h3 : ∑ j ∈ Finset.univ.erase i, ((X l i j).W n x - (X l j i).W n x) ≤
        30 * q (r (l + 1)) Y i := by
      calc _ ≤ ∑ j ∈ Finset.univ.erase i, 30 * om (r (l + 1)) i j Y := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have a1 := (abs_le.1 ((X l i j).bound n hn x hx)).2
            have a2 := (abs_le.1 ((X l j i).bound n hn x hx)).1
            rw [om_symm] at a2
            change _ ≤ 15 * om (r (l + 1)) i j Y at a1
            change -(15 * om (r (l + 1)) i j Y) ≤ _ at a2
            linarith
        _ = 30 * (q (r (l + 1)) Y i * (1 - q (r (l + 1)) Y i)) := by rw [← Finset.mul_sum, sum_om]
        _ ≤ _ := by nlinarith [q_pos (r (l + 1)) Y i]
    have h4 := mul_le_mul_of_nonneg_left h3 ha
    have h5 := mul_le_mul_of_nonneg_right (h.small l l.2) (q_pos (r (l + 1)) Y i).le
    linarith
  have h3 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ h2 l
  rw [← Finset.mul_sum] at h3
  rw [Finset.sum_range_succ', Finset.sum_range] at h1
  have h4 : 0 ≤ bt 0 * q (r 0) Y i := mul_nonneg (bt_pos 0).le (q_pos _ _ _).le
  rw [full]
  linarith

/-- The slope of the rule in the loss of expert `i` in round `s`. -/
def fslope (r : ℕ → ℝ) (α : ℕ → ℝ) (L k : ℕ)
    (X : ∀ (l : Fin L) (i j : Fin N), Xfer T k (R l) (r (l + 1)) (σ l) δ i j)
    (x : ℕ → Fin N → ℝ) (n s : ℕ) (i : Fin N) : ℝ :=
  bslope r (L + 1) k x n s i - ∑ l : Fin L, α l * ∑ j ∈ Finset.univ.erase i,
    ((X l i j).V n s i x - (X l j i).V n s i x)

omit [NeZero N] in
theorem full_update (hn : n ≤ T) {s : ℕ} (hs : s < n) (i : Fin N) (y : ℝ) :
    full r α L k X (Function.update x s (Function.update (x s) i y)) n i =
      full r α L k X x n i + fslope r α L k X x n s i * (y - x s i) := by
  have e : ∀ (l : Fin L) (j : Fin N),
      (X l i j).W n (Function.update x s (Function.update (x s) i y)) -
        (X l j i).W n (Function.update x s (Function.update (x s) i y)) =
      ((X l i j).W n x - (X l j i).W n x) +
        (y - x s i) * ((X l i j).V n s i x - (X l j i).V n s i x) := by
    intro l j
    rw [(X l i j).upd n hn s hs i (.inl rfl), (X l j i).upd n hn s hs i (.inr rfl)]; ring
  simp only [full, fslope, e, Finset.sum_add_distrib, mul_add]
  rw [base_update r (L + 1) k x hs]
  simp only [← Finset.mul_sum, mul_left_comm (α _) (y - x s i)]
  ring

omit [NeZero N] in
theorem fslope_congr {s : ℕ} (hs : s < T) {x' : ℕ → Fin N → ℝ} (hx : ∀ u, u ≠ s → x' u = x u)
    (i : Fin N) : fslope r α L k X x' n s i = fslope r α L k X x n s i := by
  rw [fslope, fslope, bslope_congr r (L + 1) k hx]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ congrArg (fun S ↦ α l * S) ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(X l i j).congr n s hs i x x' hx, (X l j i).congr n s hs i x x' hx]

theorem fslope_neg (h : Par N T L k r R σ α) (hx : ∀ s m, x s m ∈ Set.Icc (0 : ℝ) 1) (hn : n ≤ T)
    {s : ℕ} (hs : s < n) (i : Fin N) : fslope r α L k X x n s i < 0 := by
  have h1 := bslope_le (s := s) h.lev hx hn i
  set Y := ∑ u ∈ (Finset.range n).erase s, x u with hY
  have h2 : ∀ l : Fin L, -(α l * ∑ j ∈ Finset.univ.erase i,
      ((X l i j).V n s i x - (X l j i).V n s i x)) ≤
        1 / 4 * (bt (l + 1) * ownd (r (l + 1)) i Y) := by
    intro l
    have ha := h.weight l l.2
    have hR := h.rad l l.2
    have h3 : -∑ j ∈ Finset.univ.erase i, ((X l i j).V n s i x - (X l j i).V n s i x) ≤
        40 / R l * (q (r (l + 1)) Y i * (1 - q (r (l + 1)) Y i)) := by
      rw [← sum_om, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have a1 := (abs_le.1 ((X l i j).slope n hn s hs i x hx)).1
      have a2 := (abs_le.1 ((X l j i).slope n hn s hs i x hx)).2
      rw [om_symm] at a2
      rw [cum_update_zero x hs, ← hY] at a1 a2
      have : 40 / R l * om (r (l + 1)) i j Y = 2 * (20 / R l * om (r (l + 1)) i j Y) := by ring
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 ha
    have h5 : 0 ≤ q (r (l + 1)) Y i * (1 - q (r (l + 1)) Y i) := by
      rw [← sum_om]; exact Finset.sum_nonneg fun _ _ ↦ (mq_pos _ _).le
    have h6 := mul_le_mul_of_nonneg_right (h.small' l l.2) h5
    rw [ownd]
    have h7 : α l * (40 / R l * (q (r (l + 1)) Y i * (1 - q (r (l + 1)) Y i))) ≤
        1 / 4 * (bt (l + 1) * (r (l + 1) * (q (r (l + 1)) Y i * (1 - q (r (l + 1)) Y i)))) := by
      have e1 : α l * (40 / R l * (q (r (l + 1)) Y i * (1 - q (r (l + 1)) Y i))) =
          1 / 4 * ((160 * α l * (q (r (l + 1)) Y i * (1 - q (r (l + 1)) Y i))) / R l) := by ring
      rw [e1]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [div_le_iff₀ hR]
      linarith
    linarith
  have h3 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ h2 l
  rw [← Finset.mul_sum, Finset.sum_neg_distrib] at h3
  rw [Finset.sum_range_succ', Finset.sum_range] at h1
  have h4 : 0 < bt 0 * ownd (r 0) i Y := by
    refine mul_pos (bt_pos 0) ?_
    rw [ownd, ← sum_om]
    refine mul_pos h.pos (Finset.sum_pos (fun _ _ ↦ mq_pos _ _) ?_)
    have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 h.two
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, by simp [hj]⟩
  rw [fslope]
  linarith

/-- The rule of the mechanism. -/
def fullRule (h : Par N T L k r R σ α) : Rule N T where
  p n x := full r α L k X (ext x) n
  measurable n _ i := by
    refine (measurable_base r (L + 1) k n i).sub (Finset.measurable_sum _ fun l _ ↦
      measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ ?_))
    exact ((X l i j).meas n).sub ((X l j i).meas n)
  nonneg n hn x hx i := full_nonneg X h (ext_mem hx) hn i
  sum_one n _ x _ := sum_full X (ext x) n
  slope n hn s i := by
    refine ⟨fun x ↦ fslope r α L k X (ext x) n s i,
      fun x hx ↦ fslope_neg X h (ext_mem hx) hn s.2 i, fun x v ↦ ?_, fun x _ y _ ↦ ?_⟩
    · exact fslope_congr X (s.2.trans_le hn) (fun u hu ↦ by
        rw [ext_update, Function.update_of_ne hu]) i
    · rw [ext_set, full_update X hn s.2, ext_val]

omit [NeZero N] in
theorem full_past (hn : n ≤ T) {x x' : ℕ → Fin N → ℝ} (hx : ∀ s < n, x s = x' s) (i : Fin N) :
    full r α L k X x n i = full r α L k X x' n i := by
  have h1 : ∀ j, avgOp k i j x (Finset.range n) = avgOp k i j x' (Finset.range n) := fun j ↦ by
    have h : ∀ s ∈ Finset.range n, x s = x' s := fun s hs ↦ hx s (Finset.mem_range.1 hs)
    rw [avgOp, avgOp, E_congr (fun s hs ↦ by rw [h s hs]) (fun s hs ↦ by rw [h s hs])]
  have h2 : ∀ l i j, (X l i j).W n x = (X l i j).W n x' := fun l i j ↦ (X l i j).past n hn x x' hx
  simp only [full, base, h1, h2]

/-! ## Regret -/

omit [NeZero N] in
theorem sum_pairs_le {f : Fin N → Fin N → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i j, f i j ≤ c) :
    ∑ i, ∑ j ∈ Finset.univ.erase i, f i j ≤ N ^ 2 * c := by
  have h1 : ∀ i, ∑ j ∈ Finset.univ.erase i, f i j ≤ N * c := fun i ↦ by
    refine (Finset.sum_le_sum fun j _ ↦ h i j).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i _) fun _ _ _ ↦ hc).trans ?_
    simp
  refine (Finset.sum_le_sum fun i _ ↦ h1 i).trans (le_of_eq ?_)
  simp; ring

/-- At each level the gain of the extra transfers pays for the error. -/
theorem level_le (hx : ∀ s m, x s m ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) (l : Fin L)
    (hR : 0 < R l) (hα : 0 ≤ α l) (hσ : 0 ≤ σ l) (hr : 0 ≤ r (l + 1))
    (hprod : 450000 * (r (l + 1) * R l) * N ^ 2 ≤ 1)
    (heps : 1000 * N ^ 2 * eps N k (σ l) ≤ α l) :
    1 / 2 * cc l * ∑ i, ∑ j ∈ Finset.univ.erase i,
        ∑ n ∈ Finset.range T, efld (r (l + 1)) k i j x n (cum x n) * (x n i - x n j) -
      α l * ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ n ∈ Finset.range T,
        (X l i j).W n x * (x n i - x n j) ≤
      N ^ 2 * (T * δ) + 1600 * (α l * N ^ 2 * (R l + T / R l)) := by
  set θ := r (l + 1) with hθ
  set ε := eps N k (σ l) with hε'
  have hε : 0 ≤ ε := eps_nonneg hσ
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  set K := pathK T (R l) θ x with hK
  set S := ∑ i, ∑ j ∈ Finset.univ.erase i, (X l i j).S x with hS
  have hA : ∀ i j, 0 ≤ pathA T (R l) θ 0 i j x := fun i j ↦ pathA_nonneg _ _ _
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hA _ _
  have hKS : K ≤ S := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h0 : pathA T (R l) θ 0 i i x = 0 := Finset.sum_eq_zero fun n _ ↦ by
      simp [cut, walk_self, clamp]
    rw [h0, zero_add]
    exact Finset.sum_le_sum fun j _ ↦ (X l i j).le x hx
  have hS0 : 0 ≤ S := hK0.trans hKS
  -- the error
  have h1 : ∑ i, ∑ j ∈ Finset.univ.erase i,
      ∑ n ∈ Finset.range T, efld θ k i j x n (cum x n) * (x n i - x n j) ≤
      N ^ 2 * (T * δ + ε * (64 * R l + 48 * K)) + ε * (3 * S) := by
    have h2 : ∀ i j, ∑ n ∈ Finset.range T, efld θ k i j x n (cum x n) * (x n i - x n j) ≤
        (T * δ + ε * (64 * R l + 48 * K)) + ε * (3 * (X l i j).S x) := fun i j ↦ by
      have := (le_abs_self _).trans ((X l i j).err x hx)
      linarith
    refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h2 i j).trans ?_
    simp only [Finset.sum_add_distrib]
    refine add_le_add ?_ (le_of_eq ?_)
    · rw [← Finset.sum_add_distrib]
      simp only [← Finset.sum_add_distrib]
      exact sum_pairs_le (by positivity) fun _ _ ↦ le_rfl
    · rw [hS]; simp only [Finset.mul_sum]
  -- the gain
  have h3 : 1 / 9 * S - N ^ 2 * (25000 * (θ * R l) * K + 1500 * (R l + T / R l)) ≤
      ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ n ∈ Finset.range T,
        (X l i j).W n x * (x n i - x n j) := by
    have h4 : ∀ i j, 1 / 9 * (X l i j).S x -
        (25000 * (θ * R l) * K + 1500 * (R l + T / R l)) ≤
        ∑ n ∈ Finset.range T, (X l i j).W n x * (x n i - x n j) := fun i j ↦ by
      have := (X l i j).gain x hx
      linarith
    refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ h4 i j)
    simp only [Finset.sum_sub_distrib]
    refine sub_le_sub (le_of_eq ?_) (sum_pairs_le (by positivity) fun _ _ ↦ le_rfl)
    rw [hS]; simp only [Finset.mul_sum]
  have h5 := mul_le_mul_of_nonneg_left h3 hα
  have hc := cc_mem l
  set Err := ∑ i, ∑ j ∈ Finset.univ.erase i,
      ∑ n ∈ Finset.range T, efld θ k i j x n (cum x n) * (x n i - x n j)
  have hB0 : 0 ≤ N ^ 2 * (T * δ + ε * (64 * R l + 48 * K)) + ε * (3 * S) := by positivity
  have h6 : 1 / 2 * cc l * Err ≤
      1 / 2 * (N ^ 2 * (T * δ + ε * (64 * R l + 48 * K)) + ε * (3 * S)) := by
    have a1 := mul_le_mul_of_nonneg_left h1 hc.1
    have a2 := mul_le_mul_of_nonneg_right hc.2 hB0
    linarith
  have hN2 : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN
  have h7 : ε * S ≤ N ^ 2 * ε * S := by
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hN2
  have h8 : N ^ 2 * ε * K ≤ N ^ 2 * ε * S := mul_le_mul_of_nonneg_left hKS (by positivity)
  have h9 : 1000 * (N ^ 2 * ε * S) ≤ α l * S := by
    have := mul_le_mul_of_nonneg_right heps hS0; linarith
  have h10 : 1000 * (N ^ 2 * ε * R l) ≤ α l * R l := by
    have := mul_le_mul_of_nonneg_right heps hR.le; linarith
  have h11 : 18 * (α l * (N ^ 2 * (25000 * (θ * R l) * K))) ≤ α l * S := by
    have a1 : 450000 * (θ * R l) * N ^ 2 * K ≤ 1 * S :=
      mul_le_mul hprod hKS hK0 zero_le_one
    have := mul_le_mul_of_nonneg_left a1 hα
    linarith
  have h12 : α l * R l ≤ α l * N ^ 2 * (R l + T / R l) := by
    have a1 : R l ≤ N ^ 2 * (R l + T / R l) := by
      have : 0 ≤ (T : ℝ) / R l := by positivity
      nlinarith
    have := mul_le_mul_of_nonneg_left a1 hα
    linarith
  have h13 : 0 ≤ (N : ℝ) ^ 2 * (T * δ) := by positivity
  have h14 : 0 ≤ α l * S := mul_nonneg hα hS0
  have h15 : 0 ≤ α l * R l := mul_nonneg hα hR.le
  linarith

/-- The regret of the rule for one sequence of losses. -/
theorem full_regret_le (h : Par N T L k r R σ α) (hx : ∀ s m, x s m ∈ Set.Icc (0 : ℝ) 1)
    (hδ : 0 ≤ δ) (hσ : ∀ l < L, 0 ≤ σ l) (hL : (T : ℝ) ≤ 4 ^ L)
    (hs : ∀ l < L + 1, Small (r l) T (k + 1))
    (hprod : ∀ l < L, 450000 * (r (l + 1) * R l) * N ^ 2 ≤ 1)
    (heps : ∀ l < L, 1000 * N ^ 2 * eps N k (σ l) ≤ α l) (j₀ : Fin N) :
    ∑ n ∈ Finset.range T, ∑ i, full r α L k X x n i * x n i ≤
      ∑ n ∈ Finset.range T, x n j₀ + 2 +
      ∑ l ∈ Finset.range (L + 1), bt l * ((Real.log N + 1) / r l + 3 * r l * T) +
      ∑ l ∈ Finset.range L, (N ^ 2 * (T * δ) + 1600 * (α l * N ^ 2 * (R l + T / R l))) := by
  have h1 := base_regret_le h.lev hx hL h.half hs j₀
  have h2 : ∑ n ∈ Finset.range T, ∑ i, full r α L k X x n i * x n i =
      ∑ n ∈ Finset.range T, ∑ i, base r (L + 1) k x n i * x n i -
        ∑ l : Fin L, α l * ∑ i, ∑ j ∈ Finset.univ.erase i, ∑ n ∈ Finset.range T,
          (X l i j).W n x * (x n i - x n j) := by
    have e : ∀ n, ∑ i, full r α L k X x n i * x n i = ∑ i, base r (L + 1) k x n i * x n i -
        ∑ l : Fin L, α l * ∑ i, ∑ j ∈ Finset.univ.erase i,
          (X l i j).W n x * (x n i - x n j) := fun n ↦ by
      rw [← sum_full_extra X x n (x n), ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [full, sub_mul]
    rw [Finset.sum_congr rfl fun n _ ↦ e n, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm]
  have h3 := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin L))) ↦
    level_le X hx hδ l (h.rad l l.2) (h.weight l l.2) (hσ l l.2) (h.lev.nonneg _) (hprod l l.2)
      (heps l l.2)
  rw [Finset.sum_sub_distrib] at h3
  rw [Finset.sum_range (fun l ↦ 1 / 2 * cc l * _)] at h1
  rw [h2, Finset.sum_range (fun l ↦ (N : ℝ) ^ 2 * (T * δ) + _)]
  linarith

end

end HonestForecasters
