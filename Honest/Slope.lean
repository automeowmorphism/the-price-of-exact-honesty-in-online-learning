module

public import Honest.Compare
public import Honest.Measurable

/-!
# The slopes of the corrected weights
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N : ℕ}

theorem Lop_update (e : ℝ) (x : Fin N → ℝ) (j : Fin N) (y : ℝ) :
    Lop e (Function.update x j y) = Lop e x + ((y - x j) / e) • (sh (bv j e) 1 - 1) := by
  rw [Lop, Lop, add_assoc]
  congr 1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ (x i / e) • (sh (bv i e) 1 - 1))
      (Finset.mem_univ j),
    Function.update_self,
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)],
    show y / e = x j / e + (y - x j) / e by ring, add_smul]
  abel

/-- The corrected average for expert `i` with reserve `a`. -/
def avgOp (k : ℕ) (i a : Fin N) (x : ℕ → Fin N → ℝ) (A : Finset ℕ) : Op N :=
  E (fun s ↦ Lop (1 / N) (x s)) (fun s ↦ est i a (x s)) A (k + 1)

/-- The coefficient of the loss of `j` in one round, where `A` has the other rounds. -/
def slopeOp (k : ℕ) (i a j : Fin N) (x : ℕ → Fin N → ℝ) (A : Finset ℕ) : Op N :=
  ((1 / (1 / N : ℝ)) • (sh (bv j (1 / N)) 1 - 1)) *
      E (fun s ↦ Lop (1 / N) (x s)) (fun s ↦ est i a (x s)) A k +
    (sh (bv j 3) (1 / 3) - sh 0 (1 / 3)) *
      U (fun s ↦ Lop (1 / N) (x s)) (fun s ↦ est i a (x s)) A k

theorem slopeOp_congr (k : ℕ) (i a j : Fin N) {x x' : ℕ → Fin N → ℝ} {A : Finset ℕ}
    (h : ∀ s ∈ A, x s = x' s) : slopeOp k i a j x A = slopeOp k i a j x' A := by
  rw [slopeOp, slopeOp,
    E_congr (fun s hs ↦ by rw [h s hs]) (fun s hs ↦ by rw [h s hs]),
    U_congr (fun s hs ↦ by rw [h s hs]) (fun s hs ↦ by rw [h s hs])]

theorem avgOp_update (k : ℕ) {i a j : Fin N} (hj : j = i ∨ j = a) (hia : i ≠ a)
    (x : ℕ → Fin N → ℝ) {A : Finset ℕ} {s : ℕ} (hs : s ∈ A) (y : ℝ) :
    avgOp k i a (Function.update x s (Function.update (x s) j y)) A =
      avgOp k i a x A + (y - x s j) • slopeOp k i a j x (A.erase s) := by
  have hc : ∀ u ∈ A.erase s, Function.update x s (Function.update (x s) j y) u = x u :=
    fun u hu ↦ Function.update_of_ne (Finset.ne_of_mem_erase hu) _ _
  have h0 : ∀ x' : ℕ → Fin N → ℝ, avgOp k i a x' A =
      Lop (1 / N) (x' s) *
        E (fun s ↦ Lop (1 / N) (x' s)) (fun s ↦ est i a (x' s)) (A.erase s) k +
      est i a (x' s) *
        U (fun s ↦ Lop (1 / N) (x' s)) (fun s ↦ est i a (x' s)) (A.erase s) k := fun x' ↦ by
    have := E_insert (fun s ↦ Lop (1 / N) (x' s)) (fun s ↦ est i a (x' s))
      (Finset.notMem_erase s A) k
    rwa [Finset.insert_erase hs] at this
  rw [h0, h0, Function.update_self, Lop_update, est_update hj hia,
    E_congr (fun u hu ↦ by rw [hc u hu]) (fun u hu ↦ by rw [hc u hu]),
    U_congr (fun u hu ↦ by rw [hc u hu]) (fun u hu ↦ by rw [hc u hu]), slopeOp,
    show (y - x s j) / (1 / N : ℝ) = (y - x s j) * (1 / (1 / N : ℝ)) by ring, mul_smul]
  simp only [add_mul, smul_mul_assoc, smul_add]
  abel

theorem exp_le_of_le {t b : ℝ} (hb : 0 < b) (h : 1 ≤ b * (1 - t)) : Real.exp t ≤ b := by
  have h1 := Real.add_one_le_exp (-t)
  have h2 := Real.exp_pos t
  have h3 : 1 ≤ b * Real.exp (-t) := h.trans (mul_le_mul_of_nonneg_left (by linarith) hb.le)
  have h4 := mul_le_mul_of_nonneg_right h3 h2.le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at h4

section
variable [NeZero N] {η : ℝ} {T k : ℕ} {x : ℕ → Fin N → ℝ} {A : Finset ℕ}

theorem slope_sign (h : Small η T (k + 1)) (hk : 1 ≤ k) (hA : A.card ≤ T)
    (hx : ∀ s, ∀ j, x s j ∈ Set.Icc (0 : ℝ) 1) {i a : Fin N} (hia : i ≠ a) (j : Fin N) (c : ℝ)
    (S : Finset (Fin N × Fin N)) (hS : S.Nonempty)
    (hD : D (bv j 1) (fun z ↦ q η z i) = fun z ↦ c * pr η S z) :
    ∃ t > 0, act (slopeOp k i a j x A) (fun z ↦ q η z i) 0 = c * t := by
  have hη := h.pos
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hB : ∀ s ∈ A, IsAvg (est i a (x s)) (x s) := fun s _ ↦ isAvg_est hia (hx s)
  set L : ℕ → Op N := fun s ↦ Lop (1 / N) (x s)
  set P : ℕ → Op N := fun s ↦ est i a (x s)
  set X := ∑ s ∈ A, x s with hX
  have hdq := differentiable_q (N := N) (η := η) i
  have hpos : 0 < pr η S X :=
    Finset.sum_pos (fun p _ ↦ mul_pos (q_pos _ _ _) (q_pos _ _ _)) hS
  obtain ⟨t, ht, h1⟩ := exists_line (differentiable_act (E L P A k) hdq) (bv j 1) 0
    (a := (1 / N : ℝ)) (by positivity)
  obtain ⟨t', ht', h2⟩ := exists_line (differentiable_act (U L P A k) hdq) (bv j 1) 0
    (a := 3) (by norm_num)
  have e1 : ((1 / N : ℝ) • (bv j 1 : Fin N → ℝ)) = bv j (1 / N) := by simp [← Pi.single_smul]
  have e2 : ((3 : ℝ) • (bv j 1 : Fin N → ℝ)) = bv j 3 := by simp [← Pi.single_smul]
  rw [e1, D_act _ hdq, hD, act_smul_fun] at h1
  rw [e2, D_act _ hdq, hD, act_smul_fun] at h2
  have ht1 : t ≤ 1 := ht.2.le.trans (by rw [div_le_one hN0]; exact hN)
  refine ⟨act (E L P A k) (pr η S) (0 + t • bv j 1) +
    act (U L P A k) (pr η S) (0 + t' • bv j 1), ?_, ?_⟩
  · have h3 : 96 / 100 * pr η S (0 + t • bv j 1 + X) ≤
        act (E L P A k) (pr η S) (0 + t • bv j 1) := by
      have := (act_E_mem h hA hB (fun s _ ↦ hx s) (r := k - 1) (by omega) S (0 + t • bv j 1)).1
      rwa [Nat.sub_add_cancel hk] at this
    have h4 := (abs_le.1 (abs_act_U_le h hA hB (fun s _ ↦ hx s) (m := k) (by omega) S
      (0 + t' • bv j 1))).1
    have h5 : pr η S X ≤ Real.exp (2 * η) * pr η S (0 + t • bv j 1 + X) := by
      rw [show 0 + t • bv j 1 + X = X + t • bv j 1 by abel]
      refine le_pr_add hη.le S X _ fun l ↦ ?_
      have := bv_mem j l
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨mul_nonneg ht.1.le this.1, by nlinarith [this.1, this.2, ht.1]⟩
    have h6 : pr η S (0 + t' • bv j 1 + X) ≤ Real.exp (6 * η) * pr η S X := by
      rw [show 0 + t' • bv j 1 + X = X + t' • bv j 1 by abel]
      refine pr_add_le hη.le S X _ fun l ↦ ?_
      have := bv_mem j l
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ⟨mul_nonneg ht'.1.le this.1, by nlinarith [this.1, this.2, ht'.1, ht'.2]⟩
    have h7 : Real.exp (2 * η) ≤ 11 / 10 := exp_le_of_le (by norm_num) (by linarith [h.le])
    have h8 : Real.exp (6 * η) ≤ 11 / 10 := exp_le_of_le (by norm_num) (by linarith [h.le])
    have h9 : (1 / 50 : ℝ) ^ k ≤ 1 / 50 := pow_le_of_le_one (by norm_num) (by norm_num) (by omega)
    have h10 := h5.trans (mul_le_mul_of_nonneg_right h7 (pr_nonneg _ _))
    have h11 := h6.trans (mul_le_mul_of_nonneg_right h8 hpos.le)
    have h12 : 101 / 100 * (1 / 50 : ℝ) ^ k * pr η S (0 + t' • bv j 1 + X) ≤
        101 / 100 * (1 / 50) * (11 / 10 * pr η S X) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h9 (by norm_num)) h11 (pr_nonneg _ _) (by norm_num)
    linarith
  · have h3 : act (slopeOp k i a j x A) (fun z ↦ q η z i) 0 =
        1 / (1 / N : ℝ) * (act (E L P A k) (fun z ↦ q η z i) (0 + bv j (1 / N : ℝ)) -
          act (E L P A k) (fun z ↦ q η z i) 0) +
        1 / 3 * (act (U L P A k) (fun z ↦ q η z i) (0 + bv j 3) -
          act (U L P A k) (fun z ↦ q η z i) 0) := by
      rw [slopeOp, map_add, LinearMap.add_apply, Pi.add_apply, act_mul, act_mul, map_smul,
        LinearMap.smul_apply, Pi.smul_apply, map_sub, map_sub, LinearMap.sub_apply,
        LinearMap.sub_apply, Pi.sub_apply, Pi.sub_apply, act_sh, act_sh, act_sh, act_one,
        add_zero, smul_eq_mul, one_mul]
      ring
    rw [h3, h1, h2]
    field_simp

end

/-! ## Measurability -/

section
variable {Ω : Type*} [MeasurableSpace Ω]

theorem MeasOp.Lop (e : ℝ) {x : Ω → Fin N → ℝ} (hx : Measurable x) :
    MeasOp fun ω ↦ HonestForecasters.Lop e (x ω) := by
  unfold HonestForecasters.Lop
  refine MeasOp.one.add (MeasOp.sum _ fun j _ ↦ ?_)
  exact MeasOp.smul (((measurable_pi_apply j).comp hx).div_const e)
    ((MeasOp.sh measurable_const measurable_const).sub MeasOp.one)

theorem MeasOp.avgOp (k : ℕ) (i a : Fin N) {x : Ω → ℕ → Fin N → ℝ}
    (hx : ∀ s, Measurable fun ω ↦ x ω s) (A : Finset ℕ) :
    MeasOp fun ω ↦ HonestForecasters.avgOp k i a (x ω) A := by
  unfold HonestForecasters.avgOp E U
  refine MeasOp.sum _ fun m _ ↦ MeasOp.sum _ fun S _ ↦ MeasOp.mul ?_ ?_
  · exact MeasOp.prod _ fun s _ ↦ (MeasOp.Lop _ (hx s)).sub (MeasOp.est i a (hx s))
  · exact MeasOp.prod _ fun s _ ↦ MeasOp.est i a (hx s)

theorem measurable_q (η : ℝ) (j : Fin N) : Measurable fun z : Fin N → ℝ ↦ q η z j := by
  unfold q
  fun_prop

end

end HonestForecasters
