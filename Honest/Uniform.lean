module

public import Honest.Mix

/-!
# The uniform upper bound

The parameters are chosen, and the regret is of order `√T (log N)^(3/2)`.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N T L k n : ℕ}

/-! ## The regret of the mechanism -/

/-- The regret of a rule that sees the past only. -/
theorem rule_regret_le {N T : ℕ} (F : (ℕ → Fin N → ℝ) → ℕ → Fin N → ℝ) (Q : Rule N T)
    (hQ : ∀ n x i, Q.p n x i = F (ext x) n i)
    (hF : ∀ n ≤ T, ∀ x x' : ℕ → Fin N → ℝ, (∀ s < n, x s = x' s) → ∀ i, F x n i = F x' n i)
    {B : ℝ} (hB : ∀ x : ℕ → Fin N → ℝ, (∀ s m, x s m ∈ Set.Icc (0 : ℝ) 1) → ∀ j,
      ∑ n ∈ Finset.range T, ∑ i, F x n i * x n i ≤ ∑ n ∈ Finset.range T, x n j + B)
    (ℓ : Loss) (hℓ : ℓ.StrictlyProper) (hN : 2 ≤ N) (b : Adversary N T) :
    regret ℓ hN (Q.mechanism ℓ hℓ) b ≤ B := by
  let X : Losses N T := fun t j ↦ (ℓ (b.b j t) (b.o t) : ℝ)
  have hX : X.InCube := fun t j ↦ (ℓ (b.b j t) (b.o t)).2
  refine regret_le_of_forall ℓ hN _ b _ fun j ↦ ?_
  have h1 : ∀ (t : Fin T) (i : Fin N), (Q.mechanism ℓ hℓ).p i t.isLt.le (b.past t) =
      F (ext X) t i := by
    intro t i
    have h2 : (Q.mechanism ℓ hℓ).p i t.isLt.le (b.past t) = Q.p t (lossesOf ℓ (b.past t)) i := rfl
    rw [h2, hQ]
    refine hF t t.isLt.le _ _ (fun s hs ↦ ?_) i
    simp only [ext, hs, hs.trans t.2, dite_true]
    rfl
  have h3 := hB (ext X) (ext_mem hX) j
  rw [Finset.sum_range, Finset.sum_range fun t ↦ ext X t j] at h3
  simp only [ext_val] at h3
  simp only [h1]
  exact h3

/-! ## The choice of the parameters -/

/-- The rates `η`, `η / 2`, … of the levels up to `L`. -/
def rt (η : ℝ) (L l : ℕ) : ℝ := if l < L + 1 then η / 2 ^ l else 0

theorem rt_of_lt {η : ℝ} {l : ℕ} (h : l < L + 1) : rt η L l = η / 2 ^ l := ite_eq_left h

theorem rt_nonneg {η : ℝ} (hη : 0 ≤ η) (L l : ℕ) : 0 ≤ rt η L l := by
  unfold rt; split_ifs <;> positivity

theorem rt_le {η : ℝ} (hη : 0 ≤ η) (L l : ℕ) : rt η L l ≤ η := by
  unfold rt
  split_ifs
  · exact div_le_self hη (one_le_pow₀ (by norm_num))
  · exact hη

theorem sum_half_le (m : ℕ) : ∑ l ∈ Finset.range m, (1 / 2 : ℝ) ^ l ≤ 2 := by
  have key : ∑ l ∈ Finset.range m, (1 / 2 : ℝ) ^ l = 2 - 2 * (1 / 2) ^ m := by
    induction m with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have : (0 : ℝ) ≤ 2 * (1 / 2) ^ m := by positivity
  linarith

/-- The largest rate is small compared with the number of rounds and marks. -/
structure Rate (η : ℝ) (T k : ℕ) : Prop where
  pos : 0 < η
  le : η ≤ 1 / 4000
  sq : η ^ 2 * (T * (k + 1)) ≤ 1 / 16000000

section
variable {η : ℝ} (h : Rate η T k)
include h

theorem Rate.sqT : η ^ 2 * T ≤ 1 / 16000000 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h.sq
  exact le_mul_of_one_le_right (by positivity) (by linarith [show (0 : ℝ) ≤ k by positivity])

theorem Rate.exp_rounds {a c : ℝ} (ha : 0 ≤ a) (haη : a ≤ η) (hc' : c ≤ 41) :
    Real.exp (c * a ^ 2) ^ T ≤ 101 / 100 := by
  rw [← Real.exp_natCast_mul]
  refine exp_le_of_le (by norm_num) ?_
  have h1 : a ^ 2 * T ≤ η ^ 2 * T :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha haη 2) (by positivity)
  have h2 := h1.trans h.sqT
  have h3 : c * (a ^ 2 * T) ≤ 41 * (1 / 16000000) := mul_le_mul hc' h2 (by positivity) (by norm_num)
  linarith

theorem Rate.tiny {a b : ℝ} {l : ℕ} (ha : 0 ≤ a) (haη : a ≤ η) (hb : 0 ≤ b)
    (hbη : b ≤ 8 * (η / 2 ^ l)) : Tiny a b T (k + 1) (1 / 1000 / 4 ^ l) where
  eta := ha
  rate := hb
  le := by
    have : (1 : ℝ) / 1000 / 4 ^ l ≤ 1 / 1000 :=
      div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    linarith
  rounds := h.exp_rounds ha haη le_rfl
  marks := by
    have h1 : Real.exp (12 * a) ≤ 11 / 10 := exp_le_of_le (by norm_num) (by linarith [h.le])
    have h2 : b ^ 2 ≤ 64 * η ^ 2 / 4 ^ l := by
      refine (pow_le_pow_left₀ hb hbη 2).trans (le_of_eq ?_)
      rw [show (4 : ℝ) ^ l = (2 ^ l) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      ring
    push_cast
    calc 144 * Real.exp (12 * a) * b ^ 2 * (T * (k + 1))
        ≤ 144 * (11 / 10) * (64 * η ^ 2 / 4 ^ l) * (T * (k + 1)) := by gcongr
      _ = 144 * (11 / 10) * 64 * (η ^ 2 * (T * (k + 1))) / 4 ^ l := by ring
      _ ≤ 144 * (11 / 10) * 64 * (1 / 16000000) / 4 ^ l := by gcongr; exact h.sq
      _ ≤ _ := by gcongr; norm_num

theorem Rate.small {a : ℝ} (ha : 0 < a) (haη : a ≤ η) : Small a T (k + 1) where
  pos := ha
  le := by linarith [h.le]
  rounds := h.exp_rounds ha.le haη (by norm_num)
  marks := by
    have h1 : Real.exp (8 * a) ≤ 11 / 10 := exp_le_of_le (by norm_num) (by linarith [h.le])
    push_cast
    calc 288 * Real.exp (8 * a) * a ^ 2 * (T * (k + 1))
        ≤ 288 * (11 / 10) * η ^ 2 * (T * (k + 1)) := by gcongr
      _ = 288 * (11 / 10) * (η ^ 2 * (T * (k + 1))) := by ring
      _ ≤ 288 * (11 / 10) * (1 / 16000000) := by gcongr; exact h.sq
      _ ≤ _ := by norm_num

theorem Rate.lev (hk : 1 ≤ k) (L : ℕ) : Lev (rt η L) T (L + 1) k where
  anti l := by
    unfold rt
    have hη := h.pos
    split_ifs with h1 h2 h2
    · rw [pow_succ]
      exact div_le_div_of_nonneg_left hη.le (by positivity) (by linarith [pow_pos two_pos l (M₀ := ℝ)])
    · omega
    · positivity
    · exact le_rfl
  nonneg := rt_nonneg h.pos.le L
  last := ite_eq_right (lt_irrefl _)
  le := (rt_le h.pos.le L 0).trans (h.le.trans (by norm_num))
  tiny l hl := by
    have hη := h.pos
    refine h.tiny (rt_nonneg hη.le L l) (rt_le hη.le L l)
      (mul_nonneg (by norm_num) (rt_nonneg hη.le L l)) ?_
    rw [rt_of_lt hl]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  one := hk

end

/-- The product of the rates with the radii of the walks, up to a power of `N`. -/
def rhoC : ℝ := min (1 / 450000) (1 / (640 * (sineC + 1)))

theorem rhoC_pos : 0 < rhoC :=
  lt_min (by norm_num) (by have := sineC_nonneg; positivity)

/-- The mechanism for general parameters. -/
theorem exists_rule {η : ℝ} (h : Rate η T k) (hk : 1 ≤ k) (hN : 2 ≤ N) (hT : 1 ≤ T)
    (hN9 : 17000000 * N ^ 9 * ((k + 1) * (1 / 1000 : ℝ) ^ (k + 1)) ≤ rhoC)
    (ℓ : Loss) (hℓ : ℓ.StrictlyProper) : ∃ M : Mechanism N T, M.OnlineICBI ∧
      ∀ b : Adversary N T, regret ℓ hN M b ≤ 90 * Real.log N / η := by
  have : NeZero N := ⟨by omega⟩
  have hη := h.pos
  have hρ0 := rhoC_pos
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hsC := sineC_nonneg
  set ρ : ℝ := rhoC / N ^ 3 with hρ
  have hρpos : 0 < ρ := by positivity
  have hρN : ρ * N ^ 2 ≤ rhoC := by
    rw [hρ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ hρ0.le
    exact pow_le_pow_right₀ hN1 (by norm_num)
  have hρ1 : ρ ≤ rhoC := div_le_self hρ0.le (one_le_pow₀ hN1)
  have hr1 : rhoC ≤ 1 / 450000 := min_le_left _ _
  have hr2 : rhoC * (640 * (sineC + 1)) ≤ 1 := by
    have := min_le_right (1 / 450000) (1 / (640 * (sineC + 1)))
    rwa [le_div_iff₀ (by positivity)] at this
  set r := rt η T with hr
  have hrl : ∀ l < T, r (l + 1) = η / 2 ^ (l + 1) := fun l hl ↦ rt_of_lt (by omega)
  set R : ℕ → ℝ := fun l ↦ ρ / r (l + 1) with hR
  set α : ℕ → ℝ := fun l ↦ ρ / (1000 * N ^ 2) / 4 ^ l with hα
  set σ : ℕ → ℝ := fun l ↦ 1 / 1000 / 4 ^ l with hσ
  set δ : ℝ := 1 / (N ^ 2 * T ^ 2) with hδ
  have hδ0 : 0 < δ := by positivity
  have hrpos : ∀ l < T, 0 < r (l + 1) := fun l hl ↦ by rw [hrl l hl]; positivity
  have hrR : ∀ l < T, r (l + 1) * R l = ρ := fun l hl ↦ mul_div_cancel₀ _ (hrpos l hl).ne'
  have hRpos : ∀ l < T, 0 < R l := fun l hl ↦ div_pos hρpos (hrpos l hl)
  have hrle : ∀ l, r l ≤ η := rt_le hη.le T
  -- the parameters of the mechanism
  have hpar : Par N T T k r R σ α := {
    lev := h.lev hk T
    two := hN
    pos := by rw [hr, rt_of_lt (by omega)]; positivity
    half := fun l hl ↦ by
      rw [hrl l hl, hr, rt_of_lt (by omega), pow_succ]; field_simp
    rad := hRpos
    weight := fun l _ ↦ by positivity
    small := fun l _ ↦ by
      have h1 : ρ / (1000 * N ^ 2) ≤ 1 / 1000 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      have h2 : α l = ρ / (1000 * N ^ 2) * (1 / 4) ^ l := by rw [hα, one_div_pow]; ring
      have h3 : (0 : ℝ) ≤ (1 / 4) ^ l := by positivity
      rw [h2, bt, pow_succ (1 / 4 : ℝ)]
      nlinarith [mul_le_mul_of_nonneg_right h1 h3]
    small' := fun l hl ↦ by
      have h1 : ρ / (1000 * N ^ 2) ≤ ρ / 1000 :=
        div_le_div_of_nonneg_left hρpos.le (by norm_num) (by nlinarith)
      have h2 : α l = ρ / (1000 * N ^ 2) * (1 / 4) ^ l := by rw [hα, one_div_pow]; ring
      have h3 : (0 : ℝ) ≤ (1 / 4) ^ l := by positivity
      have h4 : 0 ≤ ρ * (1 / 4) ^ l := by positivity
      rw [mul_assoc (bt _), hrR l hl, h2, bt, pow_succ (1 / 4 : ℝ)]
      nlinarith [mul_le_mul_of_nonneg_right h1 h3] }
  -- the extra transfers
  have hX : ∀ (l : Fin T) (i j : Fin N), Nonempty (Xfer T k (R l) (r (l + 1)) (σ l) δ i j) := by
    intro l i j
    have hl := l.2
    by_cases hij : i = j
    · subst hij
      exact exists_xfer_self (hRpos l hl) (by positivity) (hrpos l hl).le hδ0.le i
    have h1 := hrR l hl
    have h2 : PathSmall N T (R l) (r (l + 1)) := {
      theta := hrpos l hl
      rad := hRpos l hl
      le := (hrle _).trans (h.le.trans (by norm_num))
      prod := by rw [h1]; linarith
      rounds := h.exp_rounds (hrpos l hl).le (hrle _) (by norm_num) }
    refine exists_xfer h2 (h.tiny (hrpos l hl).le (hrle _) (by linarith [hrpos l hl]) ?_) ?_ hδ0 hij
    · rw [hrl l hl, pow_succ]
      refine le_of_eq ?_
      field_simp; norm_num
    · rw [h1]
      have h3 : ρ * N ≤ rhoC := le_trans (mul_le_mul_of_nonneg_left (by nlinarith) hρpos.le) hρN
      have h4 := mul_le_mul_of_nonneg_right h3 hsC
      nlinarith
  let X : ∀ (l : Fin T) (i j : Fin N), Xfer T k (R l) (r (l + 1)) (σ l) δ i j :=
    fun l i j ↦ (hX l i j).some
  -- the error is small
  have heps : ∀ l < T, 1000 * N ^ 2 * eps N k (σ l) ≤ α l := by
    intro l _
    have h1 : σ l ^ (k + 1) ≤ (1 / 1000) ^ (k + 1) / 4 ^ l := by
      rw [hσ, div_pow]
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact le_self_pow₀ (one_le_pow₀ (by norm_num)) (by omega)
    have h2 : 17000 * (N : ℝ) ^ 4 * ((k + 1) * (1 / 1000) ^ (k + 1)) ≤ ρ / (1000 * N ^ 2) := by
      rw [hρ, div_div, le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) hN9
      ring
    calc 1000 * N ^ 2 * eps N k (σ l) = 17000 * (N : ℝ) ^ 4 * ((k + 1) * σ l ^ (k + 1)) := by
          rw [eps]; ring
      _ ≤ 17000 * (N : ℝ) ^ 4 * ((k + 1) * ((1 / 1000) ^ (k + 1) / 4 ^ l)) := by gcongr
      _ = 17000 * (N : ℝ) ^ 4 * ((k + 1) * (1 / 1000) ^ (k + 1)) / 4 ^ l := by ring
      _ ≤ _ := div_le_div_of_nonneg_right h2 (by positivity)
  have hlN : 1 / 2 ≤ Real.log N := by
    have := Real.log_le_log (by norm_num) hN2
    linarith [Real.log_two_gt_d9]
  -- the costs of the levels
  have hc1 : ∑ l ∈ Finset.range (T + 1), bt l * ((Real.log N + 1) / r l + 3 * r l * T) ≤
      (3 / 2 * (Real.log N + 1) + 3) / η := by
    have h1 : ∀ l ∈ Finset.range (T + 1), bt l * ((Real.log N + 1) / r l + 3 * r l * T) ≤
        3 / 4 * ((Real.log N + 1) / η) * (1 / 2) ^ l + bt l * (3 / η) := by
      intro l hl
      have h2 : r l = η / 2 ^ l := rt_of_lt (Finset.mem_range.1 hl)
      have h3 : 3 * r l * T ≤ 3 / η := by
        rw [le_div_iff₀ hη]
        have h4 : r l * η * T ≤ η * η * T := by gcongr; exact hrle l
        have h5 := h.sqT
        nlinarith
      rw [mul_add]
      refine add_le_add (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (bt_pos l).le)
      rw [h2, bt, show (1 / 4 : ℝ) ^ l = (1 / 2) ^ l * (1 / 2) ^ l by
        rw [← mul_pow]; norm_num, one_div_pow]
      field_simp
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    have h2 : 0 ≤ 3 / 4 * ((Real.log N + 1) / η) := by positivity
    have h3 := mul_le_mul_of_nonneg_left (sum_half_le (T + 1)) h2
    have h4 := mul_le_mul_of_nonneg_right (sum_bt_le (T + 1)) (show 0 ≤ 3 / η by positivity)
    refine (add_le_add h3 h4).trans (le_of_eq ?_)
    ring
  have hc2 : ∑ l ∈ Finset.range T, ((N : ℝ) ^ 2 * (T * δ) +
      1600 * (α l * N ^ 2 * (R l + T / R l))) ≤ 1 + 16 / η := by
    have h1 : ∀ l ∈ Finset.range T, (N : ℝ) ^ 2 * (T * δ) +
        1600 * (α l * N ^ 2 * (R l + T / R l)) ≤ 1 / T + 8 / η * (1 / 2) ^ l := by
      intro l hl
      have hl' := Finset.mem_range.1 hl
      have hθ := hrpos l hl'
      set θ := r (l + 1) with hθ'
      have h2 : R l + T / R l ≤ 2 / (ρ * θ) := by
        have a1 : R l ≤ 1 / (ρ * θ) := by
          change ρ / θ ≤ _
          rw [div_le_div_iff₀ hθ (by positivity)]
          have : ρ * ρ ≤ 1 := by nlinarith
          nlinarith
        have a2 : T / R l ≤ 1 / (ρ * θ) := by
          change (T : ℝ) / (ρ / θ) ≤ _
          rw [div_div_eq_mul_div, div_le_div_iff₀ hρpos (by positivity)]
          have : θ * θ * T ≤ 1 := by
            have b1 : θ * θ * T ≤ η * η * T := by gcongr <;> exact hrle _
            have b2 := h.sqT
            nlinarith
          nlinarith
        refine (add_le_add a1 a2).trans (le_of_eq ?_)
        ring
      have h3 : (N : ℝ) ^ 2 * (T * δ) = 1 / T := by rw [hδ]; field_simp
      have h4 : α l * N ^ 2 * (2 / (ρ * θ)) = 1 / 250 / η * (1 / 2) ^ l := by
        rw [hθ', hrl l hl', show α l = ρ / (1000 * N ^ 2) / 4 ^ l from rfl, show (4 : ℝ) ^ l = 2 ^ l * 2 ^ l by rw [← mul_pow]; norm_num,
          one_div_pow, pow_succ (2 : ℝ)]
        field_simp; norm_num
      have h5 : 0 ≤ α l * N ^ 2 := by positivity
      have h6 := mul_le_mul_of_nonneg_left h2 h5
      rw [h4] at h6
      rw [h3]
      have h7 : 0 ≤ 1 / η * (1 / 2) ^ l := by positivity
      have h8 : 1 / 250 / η * (1 / 2) ^ l = 1 / 250 * (1 / η * (1 / 2) ^ l) := by ring
      have h9 : 8 / η * (1 / 2) ^ l = 8 * (1 / η * (1 / 2) ^ l) := by ring
      rw [h8] at h6
      rw [h9]
      linarith
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    have h2 := mul_le_mul_of_nonneg_left (sum_half_le T) (show 0 ≤ 8 / η by positivity)
    have h3 : (T : ℝ) * (1 / T) = 1 := by field_simp
    rw [h3]
    refine add_le_add le_rfl (h2.trans (le_of_eq ?_))
    ring
  refine ⟨(fullRule X hpar).mechanism ℓ hℓ, Rule.onlineICBI _ hℓ, fun b ↦
    rule_regret_le (fun x n i ↦ full r α T k X x n i) (fullRule X hpar) (fun _ _ _ ↦ rfl)
      (fun n hn x x' hx i ↦ full_past X hn hx i) (fun x hx j ↦ ?_) ℓ hℓ hN b⟩
  have hTL : (T : ℝ) ≤ 4 ^ T := by
    have : T ≤ 4 ^ T := (Nat.lt_pow_self (by norm_num)).le
    exact_mod_cast this
  have hreg := full_regret_le X hpar hx hδ0.le (fun l _ ↦ by positivity) hTL
    (fun l hl ↦ h.small (by rw [hr, rt_of_lt hl]; positivity) (hrle l))
    (fun l hl ↦ by rw [hrR l hl]; nlinarith) heps j
  have h1 : 1 ≤ 1 / 4000 / η := by rw [le_div_iff₀ hη]; linarith [h.le]
  have h2 : (3 / 2 * (Real.log N + 1) + 3) / η + 16 / η + 3 * (1 / 4000 / η) ≤
      90 * Real.log N / η := by
    rw [← mul_div_assoc, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hη.le
    linarith
  linarith

/-- A single constant gives a `√T (log N)^(3/2)` regret upper bound for all
strictly proper losses, all `N ≥ 2` and all `T ≥ 1`. -/
theorem uniform_upper_bound :
    ∃ C : ℝ, ∀ ℓ : Loss, ℓ.StrictlyProper →
      ∀ (N T : ℕ) (hN : 2 ≤ N), 1 ≤ T →
        ∃ M : Mechanism N T, M.OnlineICBI ∧
          ∀ a : Adversary N T,
            regret ℓ hN M a ≤
              C * Real.sqrt (T : ℝ) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) := by
  have hρ := rhoC_pos
  have hρ1 : rhoC ≤ 1 / 450000 := min_le_left _ _
  set E : ℝ := Real.log (17000000 / rhoC) with hE
  have hE0 : 0 ≤ E := Real.log_nonneg (by rw [le_div_iff₀ hρ]; linarith)
  refine ⟨360000 * Real.sqrt (2 * E + 13), fun ℓ hℓ N T hN hT ↦ ?_⟩
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  set u := Real.log N with hu
  have hlN : 1 / 2 ≤ u := by
    have := Real.log_le_log (by norm_num) hN2
    linarith [Real.log_two_gt_d9]
  set k := ⌈9 * u + E⌉₊ with hk
  have hk1 : 1 ≤ k := Nat.one_le_ceil_iff.2 (by linarith)
  have hkle : 9 * u + E ≤ k := Nat.le_ceil _
  have hklt : (k : ℝ) < 9 * u + E + 1 := Nat.ceil_lt_add_one (by linarith)
  have hkC : (k + 1 : ℝ) ≤ (2 * E + 13) * u := by nlinarith
  set w := Real.sqrt (T * (k + 1)) with hw
  have hsq : w ^ 2 = T * (k + 1) := Real.sq_sqrt (by positivity)
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hw1 : 1 ≤ w := by rw [hw, Real.one_le_sqrt]; nlinarith
  have hrate : Rate (1 / (4000 * w)) T k := {
    pos := by positivity
    le := one_div_le_one_div_of_le (by norm_num) (by linarith)
    sq := by rw [← hsq]; refine le_of_eq ?_; field_simp; norm_num }
  have hN9 : 17000000 * (N : ℝ) ^ 9 * ((k + 1) * (1 / 1000 : ℝ) ^ (k + 1)) ≤ rhoC := by
    have h1 : (k + 1 : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    have h2 : (k + 1 : ℝ) * (1 / 1000) ^ (k + 1) ≤ Real.exp (-k) := by
      calc (k + 1 : ℝ) * (1 / 1000) ^ (k + 1) ≤ 2 ^ k * (1 / 1000) ^ k := by
            refine mul_le_mul h1 ?_ (by positivity) (by positivity)
            exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
        _ = (1 / 500) ^ k := by rw [← mul_pow]; norm_num
        _ ≤ Real.exp (-1) ^ k := by
            refine pow_le_pow_left₀ (by norm_num) ?_ k
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
        _ = Real.exp (-k) := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have h3 : Real.exp (-k) ≤ Real.exp (-(9 * u + E)) := Real.exp_le_exp.2 (by linarith)
    have h4 : Real.exp (9 * u + E) = N ^ 9 * (17000000 / rhoC) := by
      rw [Real.exp_add, hE, Real.exp_log (by positivity), hu]
      congr 1
      rw [show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.exp_natCast_mul,
        Real.exp_log (by linarith)]
    calc _ ≤ 17000000 * (N : ℝ) ^ 9 * Real.exp (-(9 * u + E)) :=
          mul_le_mul_of_nonneg_left (h2.trans h3) (by positivity)
      _ = rhoC := by rw [Real.exp_neg, h4]; field_simp
  obtain ⟨M, hM, hreg⟩ := exists_rule hrate hk1 hN hT hN9 ℓ hℓ
  refine ⟨M, hM, fun a ↦ (hreg a).trans ?_⟩
  have h1 : w ≤ Real.sqrt (2 * E + 13) * Real.sqrt T * Real.sqrt u := by
    rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have := mul_le_mul_of_nonneg_left hkC (show (0 : ℝ) ≤ T by positivity)
    linarith
  have h2 : u ^ (3 / 2 : ℝ) = u * Real.sqrt u := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by linarith), Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [h2, show 90 * u / (1 / (4000 * w)) = 360000 * u * w by field_simp; norm_num]
  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 360000 * u by linarith)
  linarith

end HonestForecasters
