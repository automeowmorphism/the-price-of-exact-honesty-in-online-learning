module

public import Honest.Reserve
public import Honest.Slope

/-!
# The upper bound

The corrected weights give an Online IC-BI mechanism with regret of order `√(T log T) log N`.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N T n k : ℕ} {η : ℝ}

/-- The losses of `n` rounds, extended by zero. -/
def ext (x : Losses N n) (s : ℕ) : Fin N → ℝ := if h : s < n then x ⟨s, h⟩ else 0

theorem ext_val (x : Losses N n) (s : Fin n) : ext x s = x s := by simp [ext]

theorem ext_update (x : Losses N n) (s : Fin n) (v : Fin N → ℝ) :
    ext (Function.update x s v) = Function.update (ext x) s v := by
  funext r
  by_cases hr : r = s
  · subst hr; rw [ext_val, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne hr]
    simp only [ext]
    split_ifs with h
    · exact Function.update_of_ne (fun h' ↦ hr (by rw [← h'])) _ _
    · rfl

theorem ext_mem {x : Losses N n} (hx : x.InCube) (s : ℕ) (j : Fin N) :
    ext x s j ∈ Set.Icc (0 : ℝ) 1 := by
  simp only [ext]
  split_ifs with h
  · exact hx _ _
  · simp

theorem measurable_ext (s : ℕ) : Measurable fun x : Losses N n ↦ ext x s := by
  simp only [ext]
  split_ifs with h
  · exact measurable_pi_apply _
  · exact measurable_const

/-- The corrected weight of expert `i`. -/
def wP (η : ℝ) (k : ℕ) (a : Fin N) (x : ℕ → Fin N → ℝ) (A : Finset ℕ) (i : Fin N) : ℝ :=
  act (avgOp k i a x A) (fun z ↦ q η z i) 0

/-- The corrected weight without estimates. -/
def wH (η : ℝ) (k : ℕ) (x : ℕ → Fin N → ℝ) (A : Finset ℕ) (i : Fin N) : ℝ :=
  act (E (fun s ↦ Lop (1 / N) (x s)) (fun s ↦ sh (x s) 1) A (k + 1)) (fun z ↦ q η z i) 0

section
variable [NeZero N] {x : ℕ → Fin N → ℝ} {A : Finset ℕ}

theorem wP_nonneg (h : Small η T (k + 1)) (hA : A.card ≤ T)
    (hx : ∀ s, ∀ j, x s j ∈ Set.Icc (0 : ℝ) 1) {i a : Fin N} (hia : i ≠ a) :
    0 ≤ wP η k a x A i := by
  have := (act_E_mem h hA (fun s _ ↦ isAvg_est hia (hx s)) (fun s _ ↦ hx s) (r := k) (by omega)
    ({i} ×ˢ Finset.univ) 0).1
  rw [← q_eq_pr] at this
  exact (mul_nonneg (by norm_num) (q_pos _ _ _).le).trans this

theorem wH_nonneg (h : Small η T (k + 1)) (hA : A.card ≤ T)
    (hx : ∀ s, ∀ j, x s j ∈ Set.Icc (0 : ℝ) 1) (i : Fin N) : 0 ≤ wH η k x A i := by
  have := (act_E_mem h hA (B := fun s ↦ sh (x s) 1) (fun s _ ↦ isAvg_sh (hx s))
    (fun s _ ↦ hx s) (r := k) (by omega) ({i} ×ˢ Finset.univ) 0).1
  rw [← q_eq_pr] at this
  exact (mul_nonneg (by norm_num) (q_pos _ _ _).le).trans this

theorem abs_wP_sub_wH_le (h : Small η T (k + 1)) (hA : A.card ≤ T)
    (hx : ∀ s, ∀ j, x s j ∈ Set.Icc (0 : ℝ) 1) {i a : Fin N} (hia : i ≠ a) :
    |wP η k a x A i - wH η k x A i| ≤ err k * q η (∑ s ∈ A, x s) i := by
  have := abs_act_E_sub_le h hA (P := fun s ↦ est i a (x s)) (H := fun s ↦ sh (x s) 1)
    (fun s _ ↦ isAvg_est hia (hx s)) (fun s _ ↦ isAvg_sh (hx s)) (fun s _ ↦ hx s)
    ({i} ×ˢ Finset.univ) 0
  rw [← q_eq_pr] at this
  rw [zero_add] at this
  exact this

omit [NeZero N] in
theorem act_mark_one (y z : Fin N → ℝ) :
    act (Lop (1 / N) y - sh y 1) (fun _ ↦ 1) z = 0 := by
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, act_Lop, act_sh]
  simp

omit [NeZero N] in
theorem act_E_one (A : Finset ℕ) :
    act (E (fun s ↦ Lop (1 / N) (x s)) (fun s ↦ sh (x s) 1) A (k + 1)) (fun _ ↦ 1) 0 = 1 := by
  rw [E, Finset.sum_range_succ', U_zero, map_add, LinearMap.add_apply, Pi.add_apply, map_sum,
    LinearMap.sum_apply, Finset.sum_apply, Finset.sum_eq_zero, prod_sh, act_sh]
  · norm_num
  · intro m _
    rw [U, map_sum, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.1 (by
      rw [(Finset.mem_powersetCard.1 hS).2]; omega)
    have h0 : act (Lop (1 / N) (x s) - sh (x s) 1) (fun _ ↦ 1) = 0 :=
      funext fun z ↦ act_mark_one (x s) z
    rw [act_mul_prod_sh, ← Finset.mul_prod_erase _ _ hs, mul_comm, act_mul, h0, map_zero]
    rfl

theorem sum_wH (A : Finset ℕ) : ∑ i, wH η k x A i = 1 := by
  have h : ∑ i, (fun z : Fin N → ℝ ↦ q η z i) = fun _ ↦ 1 := by
    funext z; rw [Finset.sum_apply, sum_q]
  simp only [wH]
  rw [← Finset.sum_apply, ← map_sum, h, act_E_one]

omit [NeZero N] in
theorem slopeOp_ext (i a j : Fin N) (x : Losses N n) (s : Fin n) (v : Fin N → ℝ) :
    slopeOp k i a j (ext (Function.update x s v)) ((Finset.range n).erase s) =
      slopeOp k i a j (ext x) ((Finset.range n).erase s) :=
  slopeOp_congr k i a j fun u hu ↦ by
    rw [ext_update, Function.update_of_ne (Finset.ne_of_mem_erase hu)]

omit [NeZero N] in
theorem ext_set {x : Losses N n} (s : Fin n) (j : Fin N) (y : ℝ) :
    ext (x.set s j y) = Function.update (ext x) s (Function.update (ext x s) j y) := by
  rw [Losses.set, ext_update, ext_val]

/-- The probabilities of the experts other than the reserve. -/
def correctedPartial (h : Small η T (k + 1)) (hk : 1 ≤ k) (a : Fin N) (ha : ∃ i, i ≠ a) :
    Partial N T a where
  u n x i := (1 + err k)⁻¹ * wP η k a (ext x) (Finset.range n) i
  other := ha
  measurable n _ i _ := measurable_const.mul
    ((MeasOp.avgOp k i a (fun s ↦ measurable_ext s) _).measurable_act (measurable_q η i) 0)
  nonneg n hn x hx i hi := mul_nonneg (inv_nonneg.2 (by linarith [err_nonneg k]))
    (wP_nonneg h (by simpa using hn) (ext_mem hx) hi)
  sum_le n hn x hx := by
    have hA : (Finset.range n).card ≤ T := by simpa using hn
    rw [← Finset.mul_sum, inv_mul_le_iff₀ (by linarith [err_nonneg k]), mul_one]
    calc ∑ i ∈ Finset.univ.erase a, wP η k a (ext x) (Finset.range n) i
        ≤ ∑ i ∈ Finset.univ.erase a, (wH η k (ext x) (Finset.range n) i +
            err k * q η (∑ s ∈ Finset.range n, ext x s) i) :=
          Finset.sum_le_sum fun i hi ↦ by
            have := (abs_le.1 (abs_wP_sub_wH_le h hA (ext_mem hx) (Finset.ne_of_mem_erase hi))).2
            linarith
      _ ≤ ∑ i, (wH η k (ext x) (Finset.range n) i +
            err k * q η (∑ s ∈ Finset.range n, ext x s) i) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun i _ _ ↦
            add_nonneg (wH_nonneg h hA (ext_mem hx) i)
              (mul_nonneg (err_nonneg k) (q_pos _ _ _).le)
      _ = 1 + err k := by rw [Finset.sum_add_distrib, sum_wH, ← Finset.mul_sum, sum_q, mul_one]
  own n hn s i hi := by
    refine ⟨fun x ↦ (1 + err k)⁻¹ * act (slopeOp k i a i (ext x) ((Finset.range n).erase s))
      (fun z ↦ q η z i) 0, fun x hx ↦ ?_, fun x v ↦ ?_, fun x y ↦ ?_⟩
    · obtain ⟨t, ht, h1⟩ := slope_sign h hk (A := (Finset.range n).erase s)
        ((Finset.card_erase_le).trans (by simpa using hn)) (ext_mem hx) hi i (-η)
        ({i} ×ˢ Finset.univ.erase i) ⟨(i, a), by simp [hi.symm]⟩ (D_q_self i)
      beta_reduce
      rw [h1]
      have h2 := mul_pos h.pos ht
      have h3 : 0 < (1 + err k)⁻¹ := inv_pos.2 (by linarith [err_nonneg k])
      have := mul_pos h3 h2
      linarith
    · beta_reduce; rw [slopeOp_ext]
    · simp only [wP]
      rw [ext_set, avgOp_update k (Or.inl rfl) hi (ext x) (Finset.mem_range.2 s.2), ext_val,
        map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring
  res n hn s i hi := by
    refine ⟨fun x ↦ (1 + err k)⁻¹ * act (slopeOp k i a a (ext x) ((Finset.range n).erase s))
      (fun z ↦ q η z i) 0, fun x hx ↦ ?_, fun x v ↦ ?_, fun x y ↦ ?_⟩
    · obtain ⟨t, ht, h1⟩ := slope_sign h hk (A := (Finset.range n).erase s)
        ((Finset.card_erase_le).trans (by simpa using hn)) (ext_mem hx) hi a η
        {(i, a)} ⟨(i, a), by simp⟩ (D_q_of_ne hi)
      beta_reduce
      rw [h1]
      exact mul_pos (inv_pos.2 (by linarith [err_nonneg k])) (mul_pos h.pos ht)
    · beta_reduce; rw [slopeOp_ext]
    · simp only [wP]
      rw [ext_set, avgOp_update k (Or.inr rfl) hi (ext x) (Finset.mem_range.2 s.2), ext_val,
        map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      ring

/-! ## Regret -/

/-- The expected loss of the mechanism in one round, compared with the corrected weights. -/
theorem rule_loss_le (h : Small η T (k + 1)) (hk : 1 ≤ k) (a : Fin N) (ha : ∃ i, i ≠ a)
    (hn : n ≤ T) (x : Losses N n) (hx : x.InCube) (y : Fin N → ℝ)
    (hy : ∀ j, y j ∈ Set.Icc (0 : ℝ) 1) :
    ∑ j, (correctedPartial h hk a ha).rule.p n x j * y j ≤
      ∑ j, y j * wH η k (ext x) (Finset.range n) j + 2 * err k := by
  have hA : (Finset.range n).card ≤ T := by simpa using hn
  set R := (correctedPartial h hk a ha).rule with hR
  set w := wH η k (ext x) (Finset.range n) with hw
  set Q := q η (∑ s ∈ Finset.range n, ext x s) with hQ
  have he := err_nonneg k
  have h1 : ∑ j, (R.p n x j - w j) = 0 := by
    rw [Finset.sum_sub_distrib, R.sum_one n hn x hx, sum_wH, sub_self]
  have h2 : ∑ j, R.p n x j * y j - ∑ j, y j * w j = ∑ j, (R.p n x j - w j) * (y j - y a) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, h1, zero_mul, sub_zero, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h3 : ∀ j, (R.p n x j - w j) * (y j - y a) ≤ err k * (Q j + w j) := by
    intro j
    have hwj := wH_nonneg h hA (ext_mem hx) j
    have hQj := (q_pos η (∑ s ∈ Finset.range n, ext x s) j).le
    have hnn : 0 ≤ err k * (Q j + w j) := mul_nonneg he (add_nonneg hQj hwj)
    by_cases hj : j = a
    · subst hj; rw [sub_self, mul_zero]; exact hnn
    · have hp : R.p n x j = (1 + err k)⁻¹ * wP η k a (ext x) (Finset.range n) j := ite_eq_right hj
      have h4 := abs_le.1 (abs_wP_sub_wH_le h hA (ext_mem hx) hj)
      have h5 : |R.p n x j - w j| ≤ err k * (Q j + w j) := by
        have e : R.p n x j - w j =
            (1 + err k)⁻¹ * (wP η k a (ext x) (Finset.range n) j - w j - err k * w j) := by
          rw [hp]
          have : (1 + err k) ≠ 0 := by linarith
          field_simp
          ring
        rw [e, abs_mul, abs_of_nonneg (inv_nonneg.2 (by linarith))]
        have h6 : |wP η k a (ext x) (Finset.range n) j - w j - err k * w j| ≤
            err k * (Q j + w j) := by
          have h7 := mul_nonneg he hwj
          have h8 := mul_nonneg he hQj
          rw [abs_le]
          constructor
          · linarith [h4.1]
          · linarith [h4.2]
        exact (mul_le_of_le_one_left (abs_nonneg _)
          (inv_le_one_of_one_le₀ (by linarith))).trans h6
      have h6 : |y j - y a| ≤ 1 := abs_le.2
        ⟨by linarith [(hy j).1, (hy a).2], by linarith [(hy j).2, (hy a).1]⟩
      calc _ ≤ |(R.p n x j - w j) * (y j - y a)| := le_abs_self _
        _ = |R.p n x j - w j| * |y j - y a| := abs_mul _ _
        _ ≤ |R.p n x j - w j| := mul_le_of_le_one_right (abs_nonneg _) h6
        _ ≤ _ := h5
  have h4 : ∑ j, err k * (Q j + w j) = 2 * err k := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, sum_q, sum_wH]; ring
  have h5 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ h3 j
  rw [h4] at h5
  linarith

omit [NeZero N] in
theorem E_empty (L B : ℕ → Op N) (r : ℕ) : E L B ∅ (r + 1) = 1 := by
  rw [E, Finset.sum_range_succ', U_zero, Finset.prod_empty, Finset.sum_eq_zero, zero_add]
  intro m _
  rw [U, Finset.powersetCard_eq_empty.2 (by simp), Finset.sum_empty]

/-- The total loss of the corrected weights. -/
theorem sum_wH_loss_le (h : Small η T (k + 1)) (hx : ∀ s, ∀ j, x s j ∈ Set.Icc (0 : ℝ) 1)
    (j : Fin N) :
    ∑ t ∈ Finset.range T, ∑ i, x t i * wH η k x (Finset.range t) i ≤
      ∑ t ∈ Finset.range T, x t j + Real.log N / η + 1 / (98 * η) + 3 * η * T +
        1 / (2 * η) * ((k + 1) * (1 / 50) ^ (k + 1)) := by
  have hη := h.pos
  let V : ℕ → ℝ := fun t ↦ act (E (fun s ↦ Lop (1 / N) (x s)) (fun s ↦ sh (x s) 1)
    (Finset.range t) (k + 1)) (pot η) 0
  have h1 : ∀ t ∈ Finset.range T, ∑ i, x t i * wH η k x (Finset.range t) i ≤
      (V (t + 1) - V t) + (3 * η + 1 / (2 * η) * (T.choose k * cost η (k + 1))) := by
    intro t ht
    have htT := Finset.mem_range.1 ht
    have h2 := act_E_pot_insert h (A := Finset.range t) (by simpa using htT.le) hx
      (t := t) Finset.notMem_range_self
    rw [← Finset.range_add_one, Finset.card_range] at h2
    have h3 : (t.choose k : ℝ) * cost η (k + 1) ≤ T.choose k * cost η (k + 1) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_choose k htT.le)
        (cost_nonneg _ _)
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 / (2 * η) by positivity)
    simp only [V, wH]
    linarith
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_range_sub, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h2
  have h3 : V 0 = 0 := by
    simp only [V, Finset.range_zero, E_empty, act_one, pot_zero]
  have h4 : V T ≤ pot η (0 + ∑ s ∈ Finset.range T, x s) + 1 / (98 * η) :=
    act_E_pot_le h (by simp) (fun s _ ↦ hx s) 0
  have h5 := pot_le η (0 + ∑ s ∈ Finset.range T, x s) j hη
  rw [zero_add, Finset.sum_apply] at h5
  rw [zero_add] at h4
  have h6 := mul_le_mul_of_nonneg_left (h.mul_choose_cost (k := k) (n := T) rfl le_rfl)
    (show 0 ≤ 1 / (2 * η) by positivity)
  have h7 : (T : ℝ) * (3 * η + 1 / (2 * η) * (T.choose k * cost η (k + 1))) =
      3 * η * T + 1 / (2 * η) * (T * (T.choose k * cost η (k + 1))) := by ring
  rw [h7] at h2
  linarith

end

/-- It suffices to compare the mechanism with each fixed expert. -/
theorem regret_le_of_forall (ℓ : Loss) (hN : 2 ≤ N) (M : Mechanism N T) (a : Adversary N T)
    (C : ℝ) (h : ∀ j, ∑ t : Fin T, ∑ i, M.p i t.isLt.le (a.past t) * (ℓ (a.b i t) (a.o t) : ℝ) ≤
      ∑ t : Fin T, (ℓ (a.b j t) (a.o t) : ℝ) + C) : regret ℓ hN M a ≤ C := by
  rw [regret, sub_le_iff_le_add, ← sub_le_iff_le_add']
  exact Finset.le_inf' _ _ fun j _ ↦ by linarith [h j]

/-- The regret of the corrected mechanism for general parameters. -/
theorem corrected_regret_le [NeZero N] (h : Small η T (k + 1)) (hk : 1 ≤ k) (a : Fin N)
    (ha : ∃ i, i ≠ a) (ℓ : Loss) (hℓ : ℓ.StrictlyProper) (hN : 2 ≤ N) (b : Adversary N T) :
    regret ℓ hN ((correctedPartial h hk a ha).rule.mechanism ℓ hℓ) b ≤
      Real.log N / η + 1 / (98 * η) + 3 * η * T +
        1 / (2 * η) * ((k + 1) * (1 / 50) ^ (k + 1)) + 2 * err k * T := by
  let X : Losses N T := fun t j ↦ (ℓ (b.b j t) (b.o t) : ℝ)
  have hX : X.InCube := fun t j ↦ (ℓ (b.b j t) (b.o t)).2
  refine regret_le_of_forall ℓ hN _ b _ fun j ↦ ?_
  have h1 : ∀ t : Fin T, ∑ i, ((correctedPartial h hk a ha).rule.mechanism ℓ hℓ).p i t.isLt.le
      (b.past t) * (ℓ (b.b i t) (b.o t) : ℝ) ≤
      ∑ i, ext X t i * wH η k (ext X) (Finset.range t) i + 2 * err k := by
    intro t
    have h2 := rule_loss_le h hk a ha t.isLt.le (lossesOf ℓ (b.past t)) (lossesOf_inCube _ _)
      (X t) (hX t)
    have h3 : ∀ i, wH η k (ext (lossesOf ℓ (b.past t))) (Finset.range t) i =
        wH η k (ext X) (Finset.range t) i := by
      intro i
      have h4 : ∀ s ∈ Finset.range t.val, ext (lossesOf ℓ (b.past t)) s = ext X s := by
        intro s hs
        have hs' := Finset.mem_range.1 hs
        simp only [ext, hs', hs'.trans t.2, dite_true]
        rfl
      rw [wH, wH, E_congr (fun s hs ↦ by rw [h4 s hs]) (fun s hs ↦ by rw [h4 s hs])]
    simp only [h3] at h2
    rw [ext_val]
    exact h2
  have h2 := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ h1 t
  have h3 := sum_wH_loss_le h (ext_mem hX) j
  rw [Finset.sum_range, Finset.sum_range fun t ↦ ext X t j] at h3
  simp only [ext_val] at h2 h3
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at h2
  have h4 : ∑ t : Fin T, X t j = ∑ t : Fin T, (ℓ (b.b j t) (b.o t) : ℝ) := rfl
  rw [h4] at h3
  linarith

/-! ## The choice of the parameters -/

theorem small_params {T k : ℕ} (hT : 1 ≤ T) :
    Small (1 / (126 * Real.sqrt (T * (k + 1)))) T (k + 1) := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hk : (0 : ℝ) ≤ k := by positivity
  have h1 : (1 : ℝ) ≤ T * (k + 1) := by nlinarith
  have hs : 1 ≤ Real.sqrt (T * (k + 1)) := by rw [Real.one_le_sqrt]; exact h1
  have hsq : Real.sqrt (T * (k + 1)) ^ 2 = T * (k + 1) := Real.sq_sqrt (by linarith)
  set r := Real.sqrt (T * (k + 1)) with hr
  have hr0 : 0 < r := by linarith
  have hle : 1 / (126 * r) ≤ 1 / 126 := by
    apply one_div_le_one_div_of_le <;> linarith
  have hη2 : (1 / (126 * r)) ^ 2 * (T * (k + 1)) = 1 / 15876 := by
    rw [← hsq]; field_simp; norm_num
  refine ⟨by positivity, hle.trans (by norm_num), ?_, ?_⟩
  · have h2 : Real.exp (8 * (1 / (126 * r))) ≤ 11 / 10 :=
      exp_le_of_le (by norm_num) (by linarith)
    push_cast
    calc _ = 288 * Real.exp (8 * (1 / (126 * r))) * ((1 / (126 * r)) ^ 2 * (T * (k + 1))) := by
          ring
      _ ≤ _ := by rw [hη2]; linarith
  · rw [← Real.exp_natCast_mul]
    refine exp_le_of_le (by norm_num) ?_
    have h3 : (1 / (126 * r)) ^ 2 * T ≤ 1 / 15876 := by
      rw [← hη2]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith

theorem small_tail {T k : ℕ} (hk : Real.log (2 * T) ≤ k) (hT : 1 ≤ T) (hk1 : 1 ≤ k) :
    T * ((k + 1) * (1 / 50 : ℝ) ^ (k + 1)) ≤ 1 / 800 := by
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have h1 : 2 * (T : ℝ) ≤ 3 ^ k := by
    calc 2 * (T : ℝ) = Real.exp (Real.log (2 * T)) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp k := Real.exp_le_exp.2 hk
      _ = Real.exp 1 ^ k := by rw [← Real.exp_natCast_mul, mul_one]
      _ ≤ 3 ^ k := pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) k
  have h2 : (k + 1 : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have h3 : (6 / 50 : ℝ) ^ k ≤ 6 / 50 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
  calc T * ((k + 1) * (1 / 50 : ℝ) ^ (k + 1))
      ≤ (3 ^ k / 2) * (2 ^ k * (1 / 50 : ℝ) ^ (k + 1)) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right h2 (by positivity)) (by positivity)
          (by positivity)
    _ = 1 / 100 * (6 / 50 : ℝ) ^ k := by
        rw [show (6 / 50 : ℝ) = 3 * 2 * (1 / 50) by norm_num, mul_pow, mul_pow, pow_succ]; ring
    _ ≤ _ := by linarith

/-- An Online IC-BI mechanism with a uniform upper bound on expected belief regret. -/
theorem upper_bound (ℓ : Loss) (hℓ : ℓ.StrictlyProper)
    (N T : ℕ) (hN : 2 ≤ N) (hT : 1 ≤ T) :
    ∃ M : Mechanism N T, M.OnlineICBI ∧
      ∀ a : Adversary N T,
        regret ℓ hN M a ≤
          300 * Real.sqrt ((T : ℝ) * Real.log (2 * (T : ℝ))) * Real.log N := by
  have : NeZero N := ⟨by omega⟩
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hl2 := Real.log_two_gt_d9
  have hlT : Real.log 2 ≤ Real.log (2 * T) := Real.log_le_log (by norm_num) (by linarith)
  have hlN : Real.log 2 ≤ Real.log N :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  set k := ⌈Real.log (2 * T)⌉₊ with hk
  have hk1 : 1 ≤ k := Nat.one_le_ceil_iff.2 (by linarith)
  have hkle : Real.log (2 * T) ≤ k := Nat.le_ceil _
  have hklt : (k : ℝ) < Real.log (2 * T) + 1 := Nat.ceil_lt_add_one (by linarith)
  have h := small_params (k := k) hT
  let a : Fin N := ⟨0, by omega⟩
  have ha : ∃ i, i ≠ a := ⟨⟨1, by omega⟩, by simp [a]⟩
  refine ⟨(correctedPartial h hk1 a ha).rule.mechanism ℓ hℓ, Rule.onlineICBI _ hℓ, fun b ↦ ?_⟩
  refine (corrected_regret_le h hk1 a ha ℓ hℓ hN b).trans ?_
  set r := Real.sqrt (T * (k + 1)) with hr
  have hsq : r ^ 2 = T * (k + 1) := Real.sq_sqrt (by positivity)
  have hr1 : 1 ≤ r := by rw [hr, Real.one_le_sqrt]; nlinarith
  have hr0 : 0 < r := by linarith
  have ht := small_tail hkle hT hk1
  set τ := (k + 1 : ℝ) * (1 / 50) ^ (k + 1) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 / 800 := by nlinarith
  have hTr : (T : ℝ) ≤ r ^ 2 := by rw [hsq]; nlinarith
  have e1 : Real.log N / (1 / (126 * r)) = 126 * r * Real.log N := by field_simp
  have e2 : 1 / (98 * (1 / (126 * r))) = 126 * r / 98 := by field_simp
  have e3 : 3 * (1 / (126 * r)) * T ≤ 3 / 126 * r := by
    rw [show 3 * (1 / (126 * r)) * T = 3 / 126 * (T / r) by field_simp]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [div_le_iff₀ hr0, ← sq]; exact hTr
  have e4 : 1 / (2 * (1 / (126 * r))) * τ ≤ 63 * r / 800 := by
    rw [show 1 / (2 * (1 / (126 * r))) = 63 * r by field_simp; norm_num]
    nlinarith
  have e5 : 2 * err k * T ≤ 1 / 100 := by
    rw [err, ← hτ]; nlinarith
  have hsqrt : r ≤ 2 * Real.sqrt (T * Real.log (2 * T)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have hs2 : Real.sqrt (T * Real.log (2 * T)) ^ 2 = T * Real.log (2 * T) :=
      Real.sq_sqrt (mul_nonneg (by linarith) (by linarith))
    rw [mul_pow, hs2, hsq]
    nlinarith
  have h1 : r * Real.log N ≤ 2 * Real.sqrt (T * Real.log (2 * T)) * Real.log N :=
    mul_le_mul_of_nonneg_right hsqrt (by linarith)
  have h2 : r * (6931 / 10000) ≤ r * Real.log N := mul_le_mul_of_nonneg_left (by linarith) hr0.le
  rw [e1, e2]
  nlinarith

end HonestForecasters
