module

public import Honest.Defs

/-!
# Exponential weights

The weights `q`, the potential `pot`, and Hoeffding's lemma for finite averages.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace HonestForecasters

/-- Hoeffding's lemma for a finite average. -/
theorem sum_mul_exp_le {ι : Type*} [Fintype ι] (w y : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h1 : ∑ i, w i = 1) (h0 : ∑ i, w i * y i = 0) (a L : ℝ)
    (hy : ∀ i, y i ∈ Set.Icc a (a + L)) :
    ∑ i, w i * Real.exp (y i) ≤ Real.exp (L ^ 2 / 8) := by
  classical
  let mι : MeasurableSpace ι := ⊤
  let P : PMF ι := PMF.ofFintype (fun i ↦ ENNReal.ofReal (w i)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw i), h1, ENNReal.ofReal_one])
  have hP : ∀ f : ι → ℝ, ∫ i, f i ∂P.toMeasure = ∑ i, w i * f i := by
    intro f
    rw [PMF.integral_eq_sum]
    simp [P, ENNReal.toReal_ofReal (hw _)]
  have h := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (μ := P.toMeasure) (X := y) (a := a) (b := a + L) (measurable_of_finite y).aemeasurable
    (.of_forall hy) (by rw [hP]; exact h0)
  have h2 := h.mgf_le 1
  simp only [ProbabilityTheory.mgf, one_mul] at h2
  rw [hP] at h2
  refine h2.trans (Real.exp_le_exp.2 (le_of_eq ?_))
  simp only [add_sub_cancel_left, NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs,
    NNReal.coe_ofNat, div_pow, sq_abs]
  ring

variable {N : ℕ}

/-- The exponential weight of expert `j` at the cumulative losses `z`. -/
def q (η : ℝ) (z : Fin N → ℝ) (j : Fin N) : ℝ :=
  Real.exp (-η * z j) / ∑ m, Real.exp (-η * z m)

/-- The potential of exponential weights. -/
def pot (η : ℝ) (z : Fin N → ℝ) : ℝ :=
  -(1 / η) * Real.log ((1 / N : ℝ) * ∑ j, Real.exp (-η * z j))

section
variable [NeZero N] (η : ℝ) (z v : Fin N → ℝ) (j : Fin N)

theorem sum_exp_pos : 0 < ∑ m, Real.exp (-η * z m) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

theorem q_pos : 0 < q η z j := div_pos (Real.exp_pos _) (sum_exp_pos η z)

theorem sum_q : ∑ j, q η z j = 1 := by
  simp only [q, ← Finset.sum_div]
  exact div_self (sum_exp_pos η z).ne'

/-- Shifting the losses changes a weight by an explicit factor. -/
theorem q_add : q η (z + v) j =
    q η z j * (Real.exp (-η * v j) / ∑ m, q η z m * Real.exp (-η * v m)) := by
  have h : ∑ m, q η z m * Real.exp (-η * v m) =
      (∑ m, Real.exp (-η * (z + v) m)) / ∑ m, Real.exp (-η * z m) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [q, Pi.add_apply, mul_add, Real.exp_add]; ring
  rw [h]
  have h1 := (sum_exp_pos η z).ne'
  have h2 := (sum_exp_pos η (z + v)).ne'
  simp only [q, Pi.add_apply, mul_add, Real.exp_add] at h2 ⊢
  field_simp

theorem sum_q_mul_exp_pos : 0 < ∑ m, q η z m * Real.exp (-η * v m) :=
  Finset.sum_pos (fun m _ ↦ mul_pos (q_pos η z m) (Real.exp_pos _)) Finset.univ_nonempty

/-- Jensen's inequality for the weights. -/
theorem exp_le_sum_q_mul_exp (y : Fin N → ℝ) :
    Real.exp (∑ m, q η z m * y m) ≤ ∑ m, q η z m * Real.exp (y m) := by
  simpa using convexOn_exp.map_sum_le (t := Finset.univ) (w := q η z) (p := y)
    (fun m _ ↦ (q_pos η z m).le) (sum_q η z) (fun _ _ ↦ Set.mem_univ _)

theorem q_add_le : q η (z + v) j ≤
    q η z j * Real.exp (η * (∑ m, q η z m * v m - v j)) := by
  rw [q_add]
  refine mul_le_mul_of_nonneg_left ?_ (q_pos η z j).le
  rw [div_le_iff₀ (sum_q_mul_exp_pos η z v)]
  have h := exp_le_sum_q_mul_exp η z (fun m ↦ -η * v m)
  calc Real.exp (-η * v j)
      = Real.exp (η * (∑ m, q η z m * v m - v j)) * Real.exp (∑ m, q η z m * (-η * v m)) := by
        rw [← Real.exp_add]
        congr 1
        have : ∑ m, q η z m * (-η * v m) = -η * ∑ m, q η z m * v m := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
        rw [this]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- The reciprocal of the factor is an average of exponentials. -/
theorem q_add_mul : q η (z + v) j * ∑ m, q η z m * Real.exp (η * (v j - v m)) = q η z j := by
  rw [q_add]
  have h : ∑ m, q η z m * Real.exp (η * (v j - v m)) =
      Real.exp (η * v j) * ∑ m, q η z m * Real.exp (-η * v m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show η * (v j - v m) = η * v j + -η * v m by ring, Real.exp_add]; ring
  rw [h]
  have h1 := (sum_q_mul_exp_pos η z v).ne'
  have h2 : Real.exp (-η * v j) * Real.exp (η * v j) = 1 := by
    rw [← Real.exp_add]; simp
  set S := ∑ m, q η z m * Real.exp (-η * v m)
  rw [show q η z j * (Real.exp (-η * v j) / S) * (Real.exp (η * v j) * S) =
    q η z j * (Real.exp (-η * v j) * Real.exp (η * v j)) * (S / S) by ring, h2, div_self h1]
  ring

theorem pot_zero : pot η (0 : Fin N → ℝ) = 0 := by
  have : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  simp [pot, this]

theorem pot_le (hη : 0 < η) : pot η z ≤ z j + Real.log N / η := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h1 : (1 / N : ℝ) * Real.exp (-η * z j) ≤ (1 / N : ℝ) * ∑ j, Real.exp (-η * z j) :=
    mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun j ↦ Real.exp (-η * z j)) (fun _ _ ↦ (Real.exp_pos _).le)
      (Finset.mem_univ j)) (by positivity)
  have h2 := Real.log_le_log (by positivity) h1
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp, one_div,
    Real.log_inv] at h2
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / η)
  simp only [pot]
  rw [one_div (N : ℝ)]
  have : 1 / η * (-Real.log N + -η * z j) = -(z j + Real.log N / η) := by field_simp; ring
  rw [this] at h3
  linarith

end

end HonestForecasters
