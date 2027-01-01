module

public import Honest.Operators

/-!
# Measurability of families of operators
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- A family of operators that preserves joint measurability. -/
def MeasOp (R : Ω → Op N) : Prop :=
  ∀ g : Ω × (Fin N → ℝ) → ℝ, Measurable g →
    Measurable fun p : Ω × (Fin N → ℝ) ↦ act (R p.1) (fun z ↦ g (p.1, z)) p.2

theorem measurable_rest (i a : Fin N) :
    Measurable (rest i a : (Fin N → ℝ) → Fin N → ℝ) := by
  refine Measurable.of_eval fun j ↦ ?_
  by_cases hj : j = i ∨ j = a
  · simp only [rest, hj, ite_true]; exact measurable_const
  · simp only [rest, hj, ite_false]; exact measurable_pi_apply j

namespace MeasOp

variable {R S : Ω → Op N}

theorem mul (hR : MeasOp R) (hS : MeasOp S) : MeasOp fun x ↦ R x * S x := by
  intro g hg
  simp only [act_mul]
  exact hR _ (hS g hg)

theorem add (hR : MeasOp R) (hS : MeasOp S) : MeasOp fun x ↦ R x + S x := by
  intro g hg
  simp only [map_add, LinearMap.add_apply, Pi.add_apply]
  exact (hR g hg).add (hS g hg)

theorem sub (hR : MeasOp R) (hS : MeasOp S) : MeasOp fun x ↦ R x - S x := by
  intro g hg
  simp only [map_sub, LinearMap.sub_apply, Pi.sub_apply]
  exact (hR g hg).sub (hS g hg)

theorem sh {u : Ω → Fin N → ℝ} {c : Ω → ℝ} (hu : Measurable u) (hc : Measurable c) :
    MeasOp fun x ↦ HonestForecasters.sh (u x) (c x) := by
  intro g hg
  simp only [act_sh]
  exact (hc.comp measurable_fst).mul
    (hg.comp (measurable_fst.prodMk (measurable_snd.add (hu.comp measurable_fst))))

theorem smul {c : Ω → ℝ} (hc : Measurable c) (hR : MeasOp R) : MeasOp fun x ↦ c x • R x := by
  intro g hg
  simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul]
  exact (hc.comp measurable_fst).mul (hR g hg)

theorem zero : MeasOp fun _ : Ω ↦ (0 : Op N) := by
  intro g _
  simp only [map_zero, LinearMap.zero_apply, Pi.zero_apply]
  exact measurable_const

theorem one : MeasOp fun _ : Ω ↦ (1 : Op N) := by
  intro g hg
  simp only [map_one, one_apply_eq_self]
  exact hg

theorem sum {ι : Type*} (A : Finset ι) {R : ι → Ω → Op N} (h : ∀ s ∈ A, MeasOp (R s)) :
    MeasOp fun x ↦ ∑ s ∈ A, R s x := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using zero
  | insert s A hs ih =>
    simp only [Finset.sum_insert hs]
    exact (h s (Finset.mem_insert_self _ _)).add
      (ih fun u hu ↦ h u (Finset.mem_insert_of_mem hu))

theorem prod {ι : Type*} (A : Finset ι) {R : ι → Ω → Op N} (h : ∀ s ∈ A, MeasOp (R s)) :
    MeasOp fun x ↦ ∏ s ∈ A, R s x := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using one
  | insert s A hs ih =>
    simp only [Finset.prod_insert hs]
    exact (h s (Finset.mem_insert_self _ _)).mul
      (ih fun u hu ↦ h u (Finset.mem_insert_of_mem hu))

theorem measurable_act (hR : MeasOp R) {f : (Fin N → ℝ) → ℝ} (hf : Measurable f)
    (z : Fin N → ℝ) : Measurable fun x ↦ act (R x) f z := by
  have e : Measurable fun p : Ω × (Fin N → ℝ) ↦ f p.2 := hf.comp measurable_snd
  have h : Measurable fun p : Ω × (Fin N → ℝ) ↦ act (R p.1) (fun w ↦ f w) p.2 := hR _ e
  have h2 : Measurable fun x : Ω ↦ (x, z) := measurable_id.prodMk measurable_const
  have h3 := h.comp h2
  simp only [Function.comp_def] at h3
  exact h3

theorem est (i a : Fin N) {x : Ω → Fin N → ℝ} (hx : Measurable x) :
    MeasOp fun ω ↦ HonestForecasters.est i a (x ω) := by
  have h : ∀ j, Measurable fun ω ↦ x ω j := fun j ↦ (measurable_pi_apply j).comp hx
  have hr : Measurable fun ω ↦ (3 : ℝ) • rest i a (x ω) :=
    ((measurable_rest i a).comp hx).const_smul (3 : ℝ)
  intro g hg
  have hx' : ∀ j, Measurable fun p : Ω × (Fin N → ℝ) ↦ x p.1 j := fun j ↦ (h j).comp measurable_fst
  have hz : ∀ u : Ω → Fin N → ℝ, Measurable u →
      Measurable fun p : Ω × (Fin N → ℝ) ↦ g (p.1, p.2 + u p.1) := fun u hu ↦
    hg.comp (measurable_fst.prodMk (measurable_snd.add (hu.comp measurable_fst)))
  have h0 : Measurable fun p : Ω × (Fin N → ℝ) ↦ g (p.1, p.2) := hg
  have h1 := hz (fun _ ↦ bv i 3) measurable_const
  have h2 := hz (fun _ ↦ bv a 3) measurable_const
  have h3 := hz _ hr
  simp only [act_est]
  exact (((((measurable_const.sub (hx' i)).div_const 3).mul h0).add
    (((hx' i).div_const 3).mul h1)).add
    (((measurable_const.sub (hx' a)).div_const 3).mul h0)).add
    (((hx' a).div_const 3).mul h2) |>.add (measurable_const.mul h3)

end MeasOp

end HonestForecasters
