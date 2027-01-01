module

public import Honest.Expansion

/-!
# Changing the averages, and the potential
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N : ℕ} [NeZero N] {η : ℝ} {T k : ℕ} {x : ℕ → Fin N → ℝ} {A : Finset ℕ}

/-- The error made when the averages are changed in all rounds. -/
def err (k : ℕ) : ℝ := 101 / 50 * ((k + 1) * (1 / 50) ^ (k + 1))

theorem err_nonneg (k : ℕ) : 0 ≤ err k := by unfold err; positivity

/-- Two families of averages with the same means give nearly the same partial sums. -/
theorem abs_act_E_sub_le (h : Small η T (k + 1)) (hA : A.card ≤ T) {P H : ℕ → Op N}
    (hP : ∀ s ∈ A, IsAvg (P s) (x s)) (hH : ∀ s ∈ A, IsAvg (H s) (x s))
    (hx : ∀ s ∈ A, ∀ j, x s j ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset (Fin N × Fin N)) (z : Fin N → ℝ) :
    |act (E (fun s ↦ Lop (1 / N) (x s)) P A (k + 1)) (pr η s) z -
      act (E (fun s ↦ Lop (1 / N) (x s)) H A (k + 1)) (pr η s) z| ≤
      err k * pr η s (z + ∑ s ∈ A, x s) := by
  set L : ℕ → Op N := fun s ↦ Lop (1 / N) (x s) with hL
  set F := pr η s (z + ∑ s ∈ A, x s) with hF
  have hF0 : 0 ≤ F := pr_nonneg _ _
  let B : Finset ℕ → ℕ → Op N := fun D s ↦ if s ∈ D then P s else H s
  have hB : ∀ D, ∀ s ∈ A, IsAvg (B D s) (x s) := fun D s hs ↦ by
    simp only [B]; split_ifs
    · exact hP s hs
    · exact hH s hs
  have key : ∀ D ⊆ A, |act (E L (B D) A (k + 1)) (pr η s) z - act (E L H A (k + 1)) (pr η s) z| ≤
      D.card * (2 * ((A.card - 1).choose k * cost η (k + 1) * (101 / 100 * F))) := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro _; simp [B]
    | insert t D ht ih =>
      intro hD
      have htA := hD (Finset.mem_insert_self _ _)
      have h1 := ih fun u hu ↦ hD (Finset.mem_insert_of_mem hu)
      have hc : (A.erase t).card = A.card - 1 := Finset.card_erase_of_mem htA
      have h0 : ∀ D', act (E L (B D') A (k + 1)) (pr η s) z =
          act (L t * E L (B D') (A.erase t) k + B D' t * U L (B D') (A.erase t) k) (pr η s) z := by
        intro D'
        rw [← E_insert L (B D') (Finset.notMem_erase t A), Finset.insert_erase htA]
      have hcongr : ∀ u ∈ A.erase t, B (insert t D) u = B D u := fun u hu ↦ by
        simp [B, Finset.mem_insert, Finset.ne_of_mem_erase hu]
      have hbt : B (insert t D) t = P t := by simp [B]
      have hbt' : B D t = H t := by simp [B, ht]
      have hd : act (E L (B (insert t D)) A (k + 1)) (pr η s) z -
          act (E L (B D) A (k + 1)) (pr η s) z =
          act ((L t - H t) * U L (B D) (A.erase t) k) (pr η s) z -
            act ((L t - P t) * U L (B D) (A.erase t) k) (pr η s) z := by
        rw [h0, h0, hbt, hbt', E_congr (fun _ _ ↦ rfl) hcongr, U_congr (fun _ _ ↦ rfl) hcongr,
          ← Pi.sub_apply, ← LinearMap.sub_apply, ← map_sub, ← Pi.sub_apply, ← LinearMap.sub_apply,
          ← map_sub]
        exact congrArg (fun R ↦ act R (pr η s) z) (by ring)
      have hm : ∀ {B' : Op N}, IsAvg B' (x t) →
          |act ((L t - B') * U L (B D) (A.erase t) k) (pr η s) z| ≤
            (A.card - 1).choose k * cost η (k + 1) * (101 / 100 * F) := fun hB' ↦ by
        have := abs_act_mark_U_le (A := A.erase t) (k := k) h ((Finset.card_erase_le).trans hA)
          (fun u hu ↦ hB D u (Finset.mem_of_mem_erase hu))
          (fun u hu ↦ hx u (Finset.mem_of_mem_erase hu)) hB' (hx t htA) s z
        rwa [Finset.add_sum_erase _ _ htA, hc] at this
      have h2 := hm (hH t htA)
      have h3 := hm (hP t htA)
      rw [Finset.card_insert_of_notMem ht]
      have e : act (E L (B (insert t D)) A (k + 1)) (pr η s) z - act (E L H A (k + 1)) (pr η s) z =
          (act (E L (B (insert t D)) A (k + 1)) (pr η s) z - act (E L (B D) A (k + 1)) (pr η s) z) +
          (act (E L (B D) A (k + 1)) (pr η s) z - act (E L H A (k + 1)) (pr η s) z) := by ring
      rw [e, hd]
      refine (abs_add_le _ _).trans ?_
      have h4 := abs_sub (act ((L t - H t) * U L (B D) (A.erase t) k) (pr η s) z)
        (act ((L t - P t) * U L (B D) (A.erase t) k) (pr η s) z)
      push_cast
      linarith
  have h1 := key A subset_rfl
  rw [E_congr (B' := P) (fun _ _ ↦ rfl) fun s hs ↦ by simp [B, hs]] at h1
  refine h1.trans ?_
  have h2 := h.mul_choose_cost (k := k) (n := A.card - 1) rfl (by omega)
  have h3 : (A.card : ℝ) ≤ T := by exact_mod_cast hA
  have h4 : 0 ≤ (A.card - 1).choose k * cost η (k + 1) :=
    mul_nonneg (by positivity) (cost_nonneg _ _)
  calc A.card * (2 * ((A.card - 1).choose k * cost η (k + 1) * (101 / 100 * F)))
      = (A.card * ((A.card - 1).choose k * cost η (k + 1))) * (101 / 50 * F) := by ring
    _ ≤ (T * ((A.card - 1).choose k * cost η (k + 1))) * (101 / 50 * F) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 h4) (by positivity)
    _ ≤ ((k + 1) * (1 / 50) ^ (k + 1)) * (101 / 50 * F) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by rw [err]; ring

/-! ## The potential -/

theorem prod_one_add (l : ℕ) : ∏ i ∈ Finset.range l, ((1 : ℕ) + i : ℝ) = l.factorial := by
  induction l with
  | zero => simp
  | succ l ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring

theorem mark_pot_le (hη : 0 < η) {S : Finset ℕ} {B : ℕ → Op N} (hB : ∀ s ∈ S, IsAvg (B s) (x s))
    {B' : Op N} {y : Fin N → ℝ} (hB' : IsAvg B' y) (z : Fin N → ℝ) :
    |act ((Lop (1 / N) y - B') * ∏ s ∈ S, (Lop (1 / N) (x s) - B s)) (pot η) z| ≤
      1 / (2 * η) * cost η (S.card + 1) := by
  have h0 : ∀ z : Fin N → ℝ, (0 : ℝ) ≤ (fun _ ↦ (1 : ℝ)) z := fun _ ↦ zero_le_one
  have hK : ∀ z v : Fin N → ℝ, (∀ j, v j ∈ Set.Icc (0 : ℝ) 3) →
      (fun _ : Fin N → ℝ ↦ (1 : ℝ)) (z + v) ≤ 1 * (fun _ ↦ (1 : ℝ)) z := fun z v _ ↦ by simp
  have h1 := mark_good (d := 2 * S.card) hB' h0 hK zero_le_one (cf_nonneg hη.le 1)
    differentiable_pot fun u hu ↦ good_D_pot hη _ u hu
  have h2 := (marks_good (d := 0) (c := fun l ↦ 12 * 1 * cf η 1 (l + 1)) S B x hB h0 hK zero_le_one
    (fun l ↦ mul_nonneg (by norm_num) (cf_nonneg hη.le 1 _)) (by rwa [zero_add])).val z
  rw [mul_comm, act_mul]
  refine h2.trans ?_
  rw [cost_eq, cf, zero_add, prod_one_add]
  have h3 : ((2 * S.card + 1).factorial : ℝ) ≤ (2 * (S.card + 1) + 1).factorial := by
    exact_mod_cast Nat.factorial_le (by omega)
  have h4 : (48 * η ^ 2) ^ (S.card + 1) ≤ (48 * Real.exp (8 * η) * η ^ 2) ^ (S.card + 1) :=
    pow_le_pow_left₀ (by positivity) (by
      have := Real.one_le_exp (show 0 ≤ 8 * η by positivity)
      nlinarith [sq_nonneg η]) _
  calc _ = 1 / (2 * η) * ((48 * η ^ 2) ^ (S.card + 1) * (2 * S.card + 1).factorial) := by
        have : (48 * η ^ 2) ^ (S.card + 1) =
            12 ^ (S.card + 1) * (2 * η) ^ (2 * S.card + 1) * (2 * η) := by
          rw [mul_assoc, ← pow_succ, show 2 * S.card + 1 + 1 = 2 * (S.card + 1) by ring, pow_mul,
            ← mul_pow]
          congr 1; ring
        rw [this]
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h4 h3 (by positivity) (by positivity))
        (by positivity)

omit [NeZero N] in
theorem prod_sh (A : Finset ℕ) : ∏ s ∈ A, sh (x s) 1 = sh (∑ s ∈ A, x s) 1 := by
  induction A using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | insert s A hs ih =>
    rw [Finset.prod_insert hs, Finset.sum_insert hs, ih,
      AddMonoidAlgebra.single_mul_single, one_mul]

omit [NeZero N] in
theorem act_mul_prod_sh (Q : Op N) (A : Finset ℕ) (g : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    act (Q * ∏ s ∈ A, sh (x s) 1) g z = act Q g (z + ∑ s ∈ A, x s) := by
  rw [prod_sh, mul_comm, act_mul, act_sh, one_mul]

theorem abs_act_mark_U_pot_le (hη : 0 < η) (hx : ∀ s ∈ A, ∀ j, x s j ∈ Set.Icc (0 : ℝ) 1)
    {B' : Op N} {y : Fin N → ℝ} (hB' : IsAvg B' y) (z : Fin N → ℝ) :
    |act ((Lop (1 / N) y - B') * U (fun s ↦ Lop (1 / N) (x s)) (fun s ↦ sh (x s) 1) A k)
      (pot η) z| ≤ 1 / (2 * η) * (A.card.choose k * cost η (k + 1)) := by
  rw [U, Finset.mul_sum, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ 1 / (2 * η) * cost η (k + 1)) fun S hS ↦ ?_).trans ?_)
  · obtain ⟨hSA, hcard⟩ := Finset.mem_powersetCard.1 hS
    rw [← mul_assoc, act_mul_prod_sh, ← hcard]
    exact mark_pot_le hη (fun s hs ↦ isAvg_sh (hx s (hSA hs))) hB' _
  · rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    exact le_of_eq (by ring)

theorem abs_act_U_pot_le (h : Small η T (k + 1)) (hA : A.card ≤ T)
    (hx : ∀ s ∈ A, ∀ j, x s j ∈ Set.Icc (0 : ℝ) 1) {m : ℕ} (hm : m ≤ k) (z : Fin N → ℝ) :
    |act (U (fun s ↦ Lop (1 / N) (x s)) (fun s ↦ sh (x s) 1) A (m + 1)) (pot η) z| ≤
      1 / (2 * η) * (1 / 50) ^ (m + 1) := by
  have hη := h.pos
  rw [U, map_sum, LinearMap.sum_apply, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ 1 / (2 * η) * cost η (m + 1)) fun S hS ↦ ?_).trans ?_)
  · obtain ⟨hSA, hcard⟩ := Finset.mem_powersetCard.1 hS
    obtain ⟨s, hs⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
    rw [act_mul_prod_sh, ← Finset.mul_prod_erase _ _ hs]
    have := mark_pot_le (S := S.erase s) (x := x) (B := fun s ↦ sh (x s) 1) hη
      (fun u hu ↦ isAvg_sh (hx u (hSA (Finset.mem_of_mem_erase hu))))
      (isAvg_sh (hx s (hSA hs))) (z + ∑ s ∈ A \ S, x s)
    rwa [Finset.card_erase_of_mem hs, hcard, Nat.add_sub_cancel] at this
  · rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.choose_cost (by omega) hA) (by positivity)

/-- The corrected potential is close to the potential. -/
theorem act_E_pot_le (h : Small η T (k + 1)) (hA : A.card ≤ T)
    (hx : ∀ s ∈ A, ∀ j, x s j ∈ Set.Icc (0 : ℝ) 1) (z : Fin N → ℝ) :
    act (E (fun s ↦ Lop (1 / N) (x s)) (fun s ↦ sh (x s) 1) A (k + 1)) (pot η) z ≤
      pot η (z + ∑ s ∈ A, x s) + 1 / (98 * η) := by
  have hη := h.pos
  rw [E, Finset.sum_range_succ', U_zero, map_add, LinearMap.add_apply, Pi.add_apply, map_sum,
    LinearMap.sum_apply, Finset.sum_apply]
  have h0 : act (∏ s ∈ A, sh (x s) 1) (pot η) z = pot η (z + ∑ s ∈ A, x s) := by
    rw [prod_sh, act_sh, one_mul]
  rw [h0]
  have h1 : ∑ m ∈ Finset.range k,
      act (U (fun s ↦ Lop (1 / N) (x s)) (fun s ↦ sh (x s) 1) A (m + 1)) (pot η) z ≤
      1 / (98 * η) := by
    calc _ ≤ ∑ m ∈ Finset.range k, 1 / (2 * η) * (1 / 50) ^ (m + 1) :=
          Finset.sum_le_sum fun m hm ↦ (le_abs_self _).trans
            (abs_act_U_pot_le h hA hx (Finset.mem_range.1 hm).le z)
      _ = 1 / (2 * η) * ∑ m ∈ Finset.range k, (1 / 50) ^ (m + 1) := by rw [Finset.mul_sum]
      _ ≤ 1 / (2 * η) * (1 / 49) := mul_le_mul_of_nonneg_left (sum_geom_le k) (by positivity)
      _ = _ := by field_simp; norm_num
  linarith

/-- One more round changes the corrected potential by the loss of the corrected weights, up to
small errors. -/
theorem act_E_pot_insert (h : Small η T (k + 1)) (hA : A.card ≤ T)
    (hx : ∀ s, ∀ j, x s j ∈ Set.Icc (0 : ℝ) 1) {t : ℕ} (ht : t ∉ A) :
    ∑ j, x t j * act (E (fun s ↦ Lop (1 / N) (x s)) (fun s ↦ sh (x s) 1) A (k + 1))
        (fun z ↦ q η z j) 0 ≤
      act (E (fun s ↦ Lop (1 / N) (x s)) (fun s ↦ sh (x s) 1) (insert t A) (k + 1)) (pot η) 0 -
      act (E (fun s ↦ Lop (1 / N) (x s)) (fun s ↦ sh (x s) 1) A (k + 1)) (pot η) 0 +
      3 * η + 1 / (2 * η) * (A.card.choose k * cost η (k + 1)) := by
  have hη := h.pos
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN0 : (0 : ℝ) < N := by linarith
  set L : ℕ → Op N := fun s ↦ Lop (1 / N) (x s) with hL
  set H : ℕ → Op N := fun s ↦ sh (x s) 1 with hH
  set W := E L H A (k + 1) with hW
  set X := ∑ s ∈ A, x s with hX
  have hdq := fun j : Fin N ↦ differentiable_q (N := N) (η := η) j
  -- the derivative of a corrected weight
  have hDq : ∀ (j : Fin N) (z : Fin N → ℝ), -(2 * η * q η (z + X) j) ≤
      act W (D (bv j 1) fun z ↦ q η z j) z := by
    intro j z
    rw [D_q_self, act_smul_fun]
    have h1 := (act_E_mem h hA (B := H) (fun s _ ↦ isAvg_sh (hx s)) (fun s _ ↦ hx s) (r := k)
      (by omega) ({j} ×ˢ Finset.univ.erase j) z).2
    have h2 : pr η ({j} ×ˢ Finset.univ.erase j) (z + X) ≤ q η (z + X) j := by
      rw [show q η (z + X) j = pr η ({j} ×ˢ Finset.univ) (z + X) from
        congrFun (q_eq_pr (η := η) j) (z + X)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.product_subset_product_right (Finset.erase_subset _ _))
        fun p _ _ ↦ (mul_pos (q_pos _ _ _) (q_pos _ _ _)).le
    have h3 : act W (pr η ({j} ×ˢ Finset.univ.erase j)) z ≤ 2 * q η (z + X) j := by
      have := q_pos η (z + X) j
      refine h1.trans ?_
      nlinarith
    nlinarith
  -- each difference quotient of the corrected potential
  have hdiff : ∀ j, act W (fun z ↦ q η z j) 0 - 2 * η * (Real.exp (3 * η) * q η X j) ≤
      1 / (1 / N : ℝ) * (act W (pot η) (0 + bv j (1 / N : ℝ)) - act W (pot η) 0) := by
    intro j
    obtain ⟨t, ht, h1⟩ := exists_line (differentiable_act W differentiable_pot)
      (bv j 1) 0 (a := (1 / N : ℝ)) (by positivity)
    have e : ((1 / N : ℝ) • (bv j 1 : Fin N → ℝ)) = bv j (1 / N) := by
      simp [← Pi.single_smul]
    have hDpot : D (bv j 1) (pot η : (Fin N → ℝ) → ℝ) = fun z ↦ q η z j := by
      funext z; rw [D_pot hη]; simp [Pi.single_apply]
    rw [e, D_act _ differentiable_pot, hDpot] at h1
    rw [h1, ← mul_assoc (1 / (1 / N : ℝ)), one_div_mul_cancel (by positivity), one_mul]
    obtain ⟨t', ht', h2⟩ := exists_line (differentiable_act W (hdq j)) (bv j 1) 0 ht.1
    rw [D_act _ (hdq j)] at h2
    have h3 := hDq j (0 + t' • bv j 1)
    have ht1 : t ≤ 1 := ht.2.le.trans (by rw [div_le_one hN0]; exact hN)
    have h4 : q η (0 + t' • bv j 1 + X) j ≤ Real.exp (3 * η) * q η X j := by
      rw [show 0 + t' • bv j 1 + X = X + t' • bv j 1 by abel]
      refine (q_add_le η X _ j).trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (q_pos _ _ _).le
      have hv : ∀ i, (t' • bv j 1 : Fin N → ℝ) i ∈ Set.Icc (0 : ℝ) 3 := fun i ↦ by
        have := bv_mem j i
        simp only [Pi.smul_apply, smul_eq_mul]
        constructor
        · exact mul_nonneg ht'.1.le this.1
        · nlinarith [this.1, this.2, ht'.1, ht'.2]
      nlinarith [(sum_q_mul_mem (η := η) X _ hv).2, (hv j).1]
    have h5 : -(2 * η * (Real.exp (3 * η) * q η X j)) ≤
        act W (D (bv j 1) fun z ↦ q η z j) (0 + t' • bv j 1) := by
      have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * η by positivity)
      linarith
    have h6 : 0 ≤ 2 * η * (Real.exp (3 * η) * q η X j) :=
      mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (q_pos _ _ _).le)
    nlinarith [ht.1]
  have hexp : Real.exp (3 * η) ≤ 11 / 10 := by
    have h1 := Real.add_one_le_exp (-(3 * η))
    have h2 := h.le
    rw [Real.exp_neg] at h1
    have h3 := Real.exp_pos (3 * η)
    rw [← sub_nonneg] at h1
    have h4 := mul_nonneg h1 h3.le
    rw [sub_mul, inv_mul_cancel₀ h3.ne'] at h4
    nlinarith
  have hV : act (E L H (insert t A) (k + 1)) (pot η) 0 = act W (pot η) 0 +
      ∑ j, x t j / (1 / N) * (act W (pot η) (0 + bv j (1 / N : ℝ)) - act W (pot η) 0) -
      act ((L t - H t) * U L H A k) (pot η) 0 := by
    rw [E_insert' L H ht, map_sub, LinearMap.sub_apply, Pi.sub_apply, act_mul, hL, act_Lop]
  have hmk := (abs_le.1 (abs_act_mark_U_pot_le (k := k) (A := A) hη (fun s _ ↦ hx s)
    (isAvg_sh (hx t)) 0)).2
  have hsum : ∑ j, x t j * act W (fun z ↦ q η z j) 0 - 3 * η ≤
      ∑ j, x t j / (1 / N) * (act W (pot η) (0 + bv j (1 / N : ℝ)) - act W (pot η) 0) := by
    calc ∑ j, x t j * act W (fun z ↦ q η z j) 0 - 3 * η
        = ∑ j, (x t j * act W (fun z ↦ q η z j) 0 - 3 * η * q η X j) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_q, mul_one]
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ by
          have h1 := mul_le_mul_of_nonneg_left (hdiff j) (hx t j).1
          have h2 : 2 * η * (Real.exp (3 * η) * q η X j) ≤ 3 * η * q η X j := by
            have := mul_le_mul_of_nonneg_right hexp (mul_pos hη (q_pos η X j)).le
            have := mul_pos hη (q_pos η X j)
            linarith
          have h3 : 0 ≤ 2 * η * (Real.exp (3 * η) * q η X j) :=
            mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (q_pos _ _ _).le)
          have h4 := mul_le_mul_of_nonneg_right (hx t j).2 h3
          have e : x t j / (1 / N : ℝ) * (act W (pot η) (0 + bv j (1 / N : ℝ)) - act W (pot η) 0) =
            x t j * (1 / (1 / N : ℝ) *
              (act W (pot η) (0 + bv j (1 / N : ℝ)) - act W (pot η) 0)) := by ring
          rw [e]
          linarith
  rw [hV]
  linarith

end HonestForecasters
