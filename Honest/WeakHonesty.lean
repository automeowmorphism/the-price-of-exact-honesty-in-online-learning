module

public import Honest.Defs
public import Honest.Multilinear

/-!
# What honesty says for beliefs with two values in each round

In every round the reports of the others are a function of the outcome.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace HonestForecasters

variable {N T n m : ℕ}

/-- A round in which `i` reports `r`, the others report as in `z`, and the outcome is `o`. -/
def rd (i : Fin N) (r : unitInterval) (z : Fin N → unitInterval) (o : Fin 2) : Round N :=
  (Function.update z i r, o)

/-- The two outcomes with probabilities `1 - b` and `b`, when `i` reports `r` and the others
report `z o` at outcome `o`. -/
def dev (i : Fin N) (b r : unitInterval) (z : Fin 2 → Fin N → unitInterval) : Round N →₀ ℝ :=
  (1 - (b : ℝ)) • Finsupp.single (rd i r (z 0) 0) 1 + (b : ℝ) • Finsupp.single (rd i r (z 1) 1) 1

/-- The probability of outcome `o`. -/
def wo (b : unitInterval) (o : Fin 2) : ℝ := if o = 0 then 1 - (b : ℝ) else b

theorem dev_eq_sum (i : Fin N) (b r : unitInterval) (z : Fin 2 → Fin N → unitInterval) :
    dev i b r z = ∑ o, wo b o • Finsupp.single (rd i r (z o) o) 1 := by
  simp [dev, wo, Fin.sum_univ_two]

theorem isProb_dev (i : Fin N) (b r : unitInterval) (z : Fin 2 → Fin N → unitInterval) :
    IsProb (dev i b r z) := by
  constructor
  · intro x
    have h1 := (isProb_single (rd i r (z 0) 0)).nonneg x
    have h2 := (isProb_single (rd i r (z 1) 1)).nonneg x
    simp only [dev, add_apply, smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg (by linarith [b.2.2]) h1) (mul_nonneg b.2.1 h2)
  · rw [dev, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.smul_single,
      Finsupp.smul_single, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    simp

/-- The law of the outcome. -/
def outcomeLaw (b : unitInterval) : Measure (Fin 2) :=
  ENNReal.ofReal (1 - (b : ℝ)) • Measure.dirac 0 + ENNReal.ofReal b • Measure.dirac 1

instance (b : unitInterval) : IsProbabilityMeasure (outcomeLaw b) := by
  constructor
  simp only [outcomeLaw, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by linarith [b.2.2]) b.2.1]
  simp

theorem outcomeLaw_real (b : unitInterval) (o : Fin 2) : (outcomeLaw b).real {o} = wo b o := by
  have h1 : (0 : ℝ) ≤ 1 - b := by linarith [b.2.2]
  have h2 := b.2.1
  fin_cases o <;>
    simp [outcomeLaw, Measure.real, wo, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2]

/-- The belief with outcome probability `b` in which the others report `z o` at outcome `o`. -/
def twoPoint (i : Fin N) (b : unitInterval) (z : Fin 2 → Fin N → unitInterval) :
    ProbabilityMeasure (RoundData i) :=
  ⟨(outcomeLaw b).map fun o ↦ (o, fun j ↦ z o j),
    (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).2 inferInstance⟩

theorem twoPoint_b (i : Fin N) (b : Fin m → unitInterval)
    (z : Fin m → Fin 2 → Fin N → unitInterval) :
    Belief.b (fun s ↦ twoPoint i (b s) (z s)) = b := by
  funext s
  apply Subtype.ext
  change ((outcomeLaw (b s)).map fun o ↦ ((o, fun j ↦ z s o j) : RoundData i)).real
    {x | x.1 = 1} = b s
  rw [map_measureReal_apply (measurable_of_finite _)
    (measurableSet_eq_fun measurable_fst measurable_const)]
  have : (fun o ↦ ((o, fun j ↦ z s o j) : RoundData i)) ⁻¹' {x | x.1 = 1} = {1} := by
    ext o; simp
  rw [this, outcomeLaw_real]
  simp [wo]

theorem completeRound_eq (i : Fin N) (r : unitInterval) (z : Fin N → unitInterval) (o : Fin 2) :
    completeRound i r (o, fun j ↦ z j) = rd i r z o := by
  refine Prod.ext ?_ rfl
  funext j
  by_cases h : j = i
  · subst h; simp [completeRound, rd]
  · simp [completeRound, rd, h]

/-- The selection probability is a finite sum. -/
theorem selectionProb_twoPoint (M : Mechanism N T) (i : Fin N) (hnm : n + m ≤ T)
    (past : History N n) (b r : Fin m → unitInterval)
    (z : Fin m → Fin 2 → Fin N → unitInterval) :
    M.selectionProb i hnm past (fun s ↦ twoPoint i (b s) (z s)) r =
      ∑ o : Fin m → Fin 2, (∏ s, wo (b s) (o s)) *
        M.p i hnm (Fin.append past fun s ↦ rd i (r s) (z s (o s)) (o s)) := by
  have h1 : Belief.law (fun s ↦ twoPoint i (b s) (z s)) =
      (Measure.pi fun s ↦ outcomeLaw (b s)).map
        fun o s ↦ ((o s, fun j ↦ z s (o s) j) : RoundData i) := by
    exact (Measure.pi_map_pi (μ := fun s ↦ outcomeLaw (b s))
      (f := fun s o ↦ ((o, fun j ↦ z s o j) : RoundData i))
      fun s ↦ (measurable_of_finite _).aemeasurable).symm
  have hm : Measurable fun x : Fin m → RoundData i ↦
      M.p i hnm (Fin.append past fun s ↦ completeRound i (r s) (x s)) := by
    refine (M.measurable hnm i).comp (Measurable.of_eval fun s ↦ ?_)
    induction s using Fin.addCases with
    | left s => simp only [Fin.append_left]; exact measurable_const
    | right s =>
      simp only [Fin.append_right]
      have hs : Measurable fun x : Fin m → RoundData i ↦ x s := measurable_pi_apply s
      refine Measurable.prodMk (Measurable.of_eval fun j ↦ ?_) (measurable_fst.comp hs)
      by_cases h : j = i
      · simp only [h, dite_true]; exact measurable_const
      · simp only [h, dite_false]
        exact (measurable_pi_apply _).comp (measurable_snd.comp hs)
  rw [Mechanism.selectionProb, h1, integral_map (measurable_of_finite _).aemeasurable
    hm.aestronglyMeasurable, integral_fintype (.of_finite)]
  refine Finset.sum_congr rfl fun o _ ↦ ?_
  have h2 : (Measure.pi fun s ↦ outcomeLaw (b s)).real {o} = ∏ s, wo (b s) (o s) := by
    rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun s _ ↦ outcomeLaw_real _ _
  rw [h2, smul_eq_mul]
  simp only [completeRound_eq]

/-- The same sum as a multilinear extension. -/
theorem ml_append (F : History N (n + m) → ℝ) (i : Fin N) (past : History N n)
    (b r : Fin m → unitInterval) (z : Fin m → Fin 2 → Fin N → unitInterval) :
    ml (n + m) F (Fin.append (pts past) fun s ↦ dev i (b s) (r s) (z s)) =
      ∑ o : Fin m → Fin 2, (∏ s, wo (b s) (o s)) *
        F (Fin.append past fun s ↦ rd i (r s) (z s (o s)) (o s)) := by
  let w : Fin (n + m) → Fin 2 → ℝ := Fin.append (fun _ ↦ wo 0) fun s ↦ wo (b s)
  let x : Fin (n + m) → Fin 2 → Round N :=
    Fin.append (fun s _ ↦ past s) fun s o ↦ rd i (r s) (z s o) o
  have h1 : (Fin.append (pts past) fun s ↦ dev i (b s) (r s) (z s)) =
      fun s ↦ ∑ o, w s o • Finsupp.single (x s o) 1 := by
    funext s
    induction s using Fin.addCases with
    | left s => simp [w, x, wo]
    | right s => simp only [w, x, Fin.append_right]; exact dev_eq_sum i _ _ _
  rw [h1, ml_finite, ← (Fin.appendEquiv n m).sum_comp, Fintype.sum_prod_type]
  have h2 : ∀ a : Fin n → Fin 2, ∀ o : Fin m → Fin 2,
      (∏ s, w s (Fin.append a o s)) * F (fun s ↦ x s (Fin.append a o s)) =
      (∏ s, wo 0 (a s)) * ((∏ s, wo (b s) (o s)) *
        F (Fin.append past fun s ↦ rd i (r s) (z s (o s)) (o s))) := by
    intro a o
    rw [Fin.prod_univ_add, ← mul_assoc]
    congr 1
    · simp [w]
    · congr 1
      funext s
      induction s using Fin.addCases with
      | left s => simp [x]
      | right s => simp [x]
  have h3 : ∑ a : Fin n → Fin 2, ∏ s, wo 0 (a s) = 1 := by
    have := Finset.prod_univ_sum (fun _ : Fin n ↦ (Finset.univ : Finset (Fin 2)))
      fun _ o ↦ wo 0 o
    rw [Fintype.piFinset_univ] at this
    rw [← this]
    simp [wo]
  have h4 : ∀ a o, Fin.appendEquiv n m (a, o) = (Fin.append a o : Fin (n + m) → Fin 2) :=
    fun _ _ ↦ rfl
  simp only [h4, h2]
  rw [← Finset.sum_mul_sum, h3, one_mul]

/-- Honesty in one round, with any weights on the earlier rounds and truthful later rounds. -/
theorem weak_honesty {M : Mechanism N T} (hM : M.OnlineICBI) (i : Fin N) (hn : n ≤ T) (u : Fin n)
    (μ : Fin n → Round N →₀ ℝ) (hμ : ∀ v < u, ∀ x, 0 ≤ μ v x)
    (hμ' : ∀ v > u, ∃ b z, μ v = dev i b b z) (b r : unitInterval)
    (z : Fin 2 → Fin N → unitInterval) :
    ml n (M.p i hn) (Function.update μ u (dev i b r z)) ≤
      ml n (M.p i hn) (Function.update μ u (dev i b b z)) := by
  rcases eq_or_ne b r with rfl | hbr
  · rfl
  have key : 0 ≤ ml n (M.p i hn) (Function.update μ u (dev i b b z - dev i b r z)) := by
    refine nonneg_of_pts _ (Finset.univ.filter (· < u)) _ (fun v hv x ↦ ?_) fun h ↦ ?_
    · have := (Finset.mem_filter.1 hv).2
      rw [Function.update_of_ne this.ne]
      exact hμ v this x
    · obtain ⟨t, ht⟩ : ∃ t, t = u.val := ⟨_, rfl⟩
      obtain ⟨m, rfl⟩ : ∃ m, n = t + m := ⟨n - t, by omega⟩
      have hm : 0 < m := by omega
      -- the later rounds
      have hbz : ∀ s : Fin m, ∃ b' z', 0 < s.val → μ (Fin.natAdd t s) = dev i b' b' z' := by
        intro s
        by_cases hs : 0 < s.val
        · obtain ⟨b', z', h'⟩ := hμ' (Fin.natAdd t s) (by
            simp only [gt_iff_lt, Fin.lt_def, Fin.val_natAdd]; omega)
          exact ⟨b', z', fun _ ↦ h'⟩
        · exact ⟨b, z, fun h ↦ absurd h hs⟩
      choose b' z' hbz using hbz
      let s0 : Fin m := ⟨0, hm⟩
      let B := Function.update b' s0 b
      let R := Function.update b' s0 r
      let Z := Function.update z' s0 z
      let past : History N t := fun s ↦ h (Fin.castAdd m s)
      have hu : Fin.natAdd t s0 = u := Fin.ext (by simp [s0, ht])
      have e : ∀ r' : unitInterval, (Finset.univ.filter (· < u)).piecewise (pts h)
          (Function.update μ u (dev i b r' z)) =
          Fin.append (pts past) fun s ↦ dev i (B s) (Function.update b' s0 r' s) (Z s) := by
        intro r'
        funext s
        induction s using Fin.addCases with
        | left s =>
          have : Fin.castAdd m s < u := by
            simp only [Fin.lt_def, Fin.val_castAdd]; omega
          simp [Finset.piecewise, this, past, pts]
        | right s =>
          have hlt : ¬ Fin.natAdd t s < u := by
            simp only [Fin.lt_def, Fin.val_natAdd]; omega
          simp only [Finset.piecewise, Finset.mem_filter, Finset.mem_univ, true_and, hlt,
            ite_false, Fin.append_right]
          by_cases hs : s = s0
          · subst hs
            simp only [hu, Function.update_self, B, Z]
          · have h0 : 0 < s.val := by
              rcases Nat.eq_zero_or_pos s.val with h | h
              · exact absurd (Fin.ext h) hs
              · exact h
            have hne : Fin.natAdd t s ≠ u := fun h ↦ hs (Fin.ext (by
              have := congrArg Fin.val h; simp only [Fin.val_natAdd] at this
              simp only [s0]; omega))
            simp only [Function.update_of_ne hne, B, Z, Function.update_of_ne hs, hbz s h0]
      have hhon := hM i t m hn past (fun s ↦ twoPoint i (B s) (Z s)) R (by
        rw [twoPoint_b]
        intro h
        have := congrFun h s0
        simp only [R, B, Function.update_self] at this
        exact hbr this.symm)
      rw [twoPoint_b, selectionProb_twoPoint, selectionProb_twoPoint, ← ml_append, ← ml_append,
        ← e r, ← e b] at hhon
      have hsub : ∀ ν, (Finset.univ.filter (· < u)).piecewise (pts h) (Function.update μ u ν) =
          Function.update ((Finset.univ.filter (· < u)).piecewise (pts h) μ) u ν := by
        intro ν
        funext s
        by_cases hs : s = u
        · subst hs; simp [Finset.piecewise]
        · simp [Finset.piecewise, hs]
      rw [hsub] at hhon ⊢
      rw [hsub] at hhon
      rw [MultilinearMap.map_update_sub]
      exact (sub_pos.2 hhon).le
  rw [MultilinearMap.map_update_sub] at key
  linarith

end HonestForecasters
