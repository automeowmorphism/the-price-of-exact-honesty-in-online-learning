module

public import Honest.Defs

/-!
# When a mechanism is honest

A rule on loss vectors gives an Online IC-BI mechanism if each expert's probability is affine in
its own loss of each round, with a negative slope that does not depend on that round.
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace HonestForecasters

variable {N T n m : ℕ}

/-- The losses of all experts in `n` rounds. -/
abbrev Losses (N n : ℕ) := Fin n → Fin N → ℝ

/-- All losses lie in `[0, 1]`. -/
def Losses.InCube (x : Losses N n) : Prop := ∀ s j, x s j ∈ Set.Icc (0 : ℝ) 1

/-- Change the loss of expert `i` in round `s`. -/
def Losses.set (x : Losses N n) (s : Fin n) (i : Fin N) (y : ℝ) : Losses N n :=
  Function.update x s (Function.update (x s) i y)

/-- A rule that turns the losses of the past rounds into probabilities. -/
structure Rule (N T : ℕ) where
  p : (n : ℕ) → Losses N n → Fin N → ℝ
  measurable : ∀ n ≤ T, ∀ i, Measurable fun x ↦ p n x i
  nonneg : ∀ n ≤ T, ∀ x : Losses N n, x.InCube → ∀ i, 0 ≤ p n x i
  sum_one : ∀ n ≤ T, ∀ x : Losses N n, x.InCube → ∑ i, p n x i = 1
  slope : ∀ n ≤ T, ∀ (s : Fin n) (i : Fin N), ∃ B : Losses N n → ℝ,
    (∀ x, x.InCube → B x < 0) ∧ (∀ x v, B (Function.update x s v) = B x) ∧
    ∀ x : Losses N n, x.InCube → ∀ y ∈ Set.Icc (0 : ℝ) 1,
      p n (x.set s i y) i = p n x i + B x * (y - x s i)

/-- The losses of a history. -/
def lossesOf (ℓ : Loss) (h : History N n) : Losses N n := fun s j ↦ (ℓ ((h s).1 j) (h s).2 : ℝ)

theorem lossesOf_inCube (ℓ : Loss) (h : History N n) : (lossesOf ℓ h).InCube :=
  fun s j ↦ (ℓ ((h s).1 j) (h s).2).2

theorem Loss.StrictlyProper.strictMono_zero {ℓ : Loss} (hℓ : ℓ.StrictlyProper) :
    StrictMono fun r ↦ ℓ r 0 := by
  intro r r' h
  have h1 := hℓ r r' h.ne
  have h2 := hℓ r' r h.ne'
  simp only [Loss.expected] at h1 h2
  have hr : (r : ℝ) < r' := h
  have h0 := r.2.1
  have h3 := r'.2.2
  change (ℓ r 0 : ℝ) < ℓ r' 0
  by_contra hc
  push Not at hc
  have h4 := r.2.2
  have h5 := r'.2.1
  -- (1-r) a + r d < 0 and (1-r') a + r' d > 0 with a ≥ 0
  set a : ℝ := (ℓ r 0 : ℝ) - ℓ r' 0
  set d : ℝ := (ℓ r 1 : ℝ) - ℓ r' 1
  have e1 : (1 - (r : ℝ)) * a + r * d < 0 := by simp only [a, d]; linarith
  have e2 : 0 < (1 - (r' : ℝ)) * a + r' * d := by simp only [a, d]; linarith
  have ha : 0 ≤ a := by simp only [a]; linarith
  have hd : d < 0 := by
    by_contra hd
    push Not at hd
    have := mul_nonneg (sub_nonneg.2 h4) ha
    have := mul_nonneg h0 hd
    linarith
  nlinarith

theorem Loss.StrictlyProper.strictAnti_one {ℓ : Loss} (hℓ : ℓ.StrictlyProper) :
    StrictAnti fun r ↦ ℓ r 1 := by
  intro r r' h
  have h1 := hℓ r r' h.ne
  have h2 := hℓ r' r h.ne'
  simp only [Loss.expected] at h1 h2
  have hr : (r : ℝ) < r' := h
  have h6 : (ℓ r 0 : ℝ) < ℓ r' 0 := hℓ.strictMono_zero h
  have h4 := r.2.2
  have h5 := r'.2.1
  have h3 := r'.2.2
  change (ℓ r' 1 : ℝ) < ℓ r 1
  by_contra hc
  push Not at hc
  have := mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h6.le)
  have := mul_nonneg h5 (sub_nonneg.2 hc)
  nlinarith

theorem Loss.StrictlyProper.measurable {ℓ : Loss} (hℓ : ℓ.StrictlyProper) :
    Measurable fun x : unitInterval × Fin 2 ↦ (ℓ x.1 x.2 : ℝ) := by
  apply measurable_from_prod_countable_left
  intro o
  fin_cases o
  · exact measurable_subtypeVal.comp hℓ.strictMono_zero.monotone.measurable
  · exact measurable_subtypeVal.comp hℓ.strictAnti_one.antitone.measurable

theorem measurable_lossesOf {ℓ : Loss} (hℓ : ℓ.StrictlyProper) :
    Measurable (lossesOf ℓ : History N n → Losses N n) := by
  refine Measurable.of_eval fun s ↦ Measurable.of_eval fun j ↦ ?_
  exact hℓ.measurable.comp (f := fun h : History N n ↦ ((h s).1 j, (h s).2)) (by fun_prop)

/-- The mechanism of a rule. -/
def Rule.mechanism (R : Rule N T) (ℓ : Loss) (hℓ : ℓ.StrictlyProper) : Mechanism N T where
  choice {n} hn h :=
    { weights := Finsupp.equivFunOnFinite.symm (R.p n (lossesOf ℓ h))
      nonneg := fun i ↦ R.nonneg n hn _ (lossesOf_inCube ℓ h) i
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        exact R.sum_one n hn _ (lossesOf_inCube ℓ h) }
  measurable {n} hn i := (R.measurable n hn i).comp (measurable_lossesOf hℓ)

/-- The expected difference of two losses under a belief. -/
theorem integral_loss_sub {i : Fin N} (μ : ProbabilityMeasure (RoundData i)) (ℓ : Loss)
    (b r : unitInterval) (hb : (b : ℝ) = (μ : Measure (RoundData i)).real {x | x.1 = 1}) :
    ∫ x, ((ℓ b x.1 : ℝ) - ℓ r x.1) ∂(μ : Measure (RoundData i)) =
      ℓ.expected b b - ℓ.expected b r := by
  have hm : Measurable fun o : Fin 2 ↦ ((ℓ b o : ℝ) - ℓ r o) := measurable_of_finite _
  have hf : Measurable (Prod.fst : RoundData i → Fin 2) := measurable_fst
  have h1 := integral_map (μ := (μ : Measure (RoundData i))) hf.aemeasurable
    (f := fun o : Fin 2 ↦ ((ℓ b o : ℝ) - ℓ r o)) hm.aestronglyMeasurable
  rw [← h1]
  have : IsProbabilityMeasure ((μ : Measure (RoundData i)).map Prod.fst) :=
    ⟨by rw [Measure.map_apply hf .univ]; simp⟩
  rw [integral_fintype (Integrable.of_finite)]
  have e1 : ((μ : Measure (RoundData i)).map Prod.fst).real {1} = b := by
    rw [hb, map_measureReal_apply hf (measurableSet_singleton _)]; rfl
  have e0 : ((μ : Measure (RoundData i)).map Prod.fst).real {0} = 1 - b := by
    have h := probReal_compl_eq_one_sub (μ := (μ : Measure (RoundData i)).map Prod.fst)
      (measurableSet_singleton (1 : Fin 2))
    rw [e1] at h
    rw [← h]
    congr 1
    ext o; fin_cases o <;> simp
  simp only [Fin.sum_univ_two, e0, e1, Loss.expected, smul_eq_mul]
  ring

/-- The losses after a fixed past and upcoming rounds in which expert `i` reports `r`. -/
def upcoming (ℓ : Loss) {i : Fin N} (past : History N n) (r : Fin m → unitInterval)
    (x : Fin m → RoundData i) : Losses N (n + m) :=
  lossesOf ℓ (Fin.append past fun s ↦ completeRound i (r s) (x s))

theorem upcoming_inCube (ℓ : Loss) {i : Fin N} (past : History N n) (r : Fin m → unitInterval)
    (x : Fin m → RoundData i) : (upcoming ℓ past r x).InCube := lossesOf_inCube _ _

theorem measurable_completeRound (i : Fin N) (r : unitInterval) :
    Measurable (completeRound i r) := by
  refine Measurable.prodMk (Measurable.of_eval fun j ↦ ?_) measurable_fst
  by_cases h : j = i
  · simp only [h, dite_true]; exact measurable_const
  · simp only [h, dite_false]
    exact (measurable_pi_apply _).comp measurable_snd

theorem measurable_upcoming {ℓ : Loss} (hℓ : ℓ.StrictlyProper) {i : Fin N} (past : History N n)
    (r : Fin m → unitInterval) :
    Measurable (upcoming ℓ past r : (Fin m → RoundData i) → Losses N (n + m)) := by
  refine (measurable_lossesOf hℓ).comp (Measurable.of_eval fun s ↦ ?_)
  refine Fin.addCases (fun s ↦ ?_) (fun s ↦ ?_) s
  · simp only [Fin.append_left]; exact measurable_const
  · simp only [Fin.append_right]
    exact (measurable_completeRound i _).comp (measurable_pi_apply _)

theorem upcoming_update_report (ℓ : Loss) {i : Fin N} (past : History N n)
    (r : Fin m → unitInterval) (x : Fin m → RoundData i) (s : Fin m) (b : unitInterval) :
    upcoming ℓ past (Function.update r s b) x =
      (upcoming ℓ past r x).set (Fin.natAdd n s) i (ℓ b (x s).1) := by
  funext u
  refine Fin.addCases (fun u ↦ ?_) (fun u ↦ ?_) u
  · have : Fin.castAdd m u ≠ Fin.natAdd n s := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    funext j
    simp only [upcoming, Losses.set, Function.update_of_ne this]
    simp only [lossesOf, Fin.append_left]
  · by_cases hu : u = s
    · subst hu
      funext j
      by_cases hj : j = i
      · subst hj; simp [upcoming, Losses.set, lossesOf, completeRound]
      · simp [upcoming, Losses.set, lossesOf, completeRound, hj]
    · have : Fin.natAdd n u ≠ Fin.natAdd n s := by
        intro h; exact hu (by simpa using h)
      funext j
      simp only [upcoming, Losses.set, Function.update_of_ne this]
      simp only [lossesOf, Fin.append_right, Function.update_of_ne hu]

theorem upcoming_update_data (ℓ : Loss) {i : Fin N} (past : History N n)
    (r : Fin m → unitInterval) (x : Fin m → RoundData i) (s : Fin m) (v : RoundData i) :
    ∃ w, upcoming ℓ past r (Function.update x s v) =
      Function.update (upcoming ℓ past r x) (Fin.natAdd n s) w := by
  refine ⟨upcoming ℓ past r (Function.update x s v) (Fin.natAdd n s), ?_⟩
  funext u
  refine Fin.addCases (fun u ↦ ?_) (fun u ↦ ?_) u
  · have : Fin.castAdd m u ≠ Fin.natAdd n s := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    funext j
    simp only [upcoming, Function.update_of_ne this]
    simp only [lossesOf, Fin.append_left]
  · by_cases hu : u = s
    · subst hu; simp
    · have : Fin.natAdd n u ≠ Fin.natAdd n s := by
        intro h; exact hu (by simpa using h)
      funext j
      simp only [upcoming, Function.update_of_ne this]
      simp only [lossesOf, Fin.append_right, Function.update_of_ne hu]

theorem Rule.integrable (R : Rule N T) {ℓ : Loss} (hℓ : ℓ.StrictlyProper) {i : Fin N}
    (hnm : n + m ≤ T) (past : History N n) (D : Belief i m) (r : Fin m → unitInterval) :
    Integrable (fun x ↦ R.p (n + m) (upcoming ℓ past r x) i) D.law := by
  have : IsProbabilityMeasure D.law := by unfold Belief.law; infer_instance
  refine Integrable.of_bound (C := 1)
    ((R.measurable _ hnm i).comp (measurable_upcoming hℓ past r)).aestronglyMeasurable
    (.of_forall fun x ↦ ?_)
  have h0 := R.nonneg _ hnm _ (upcoming_inCube ℓ past r x)
  rw [Real.norm_of_nonneg (h0 i), ← R.sum_one _ hnm _ (upcoming_inCube ℓ past r x)]
  exact Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)

/-- Correcting one dishonest report strictly increases the probability of selection. -/
theorem Rule.correct_one (R : Rule N T) {ℓ : Loss} (hℓ : ℓ.StrictlyProper) {i : Fin N}
    (hnm : n + m ≤ T) (past : History N n) (D : Belief i m) (r : Fin m → unitInterval)
    (s : Fin m) (hs : r s ≠ D.b s) :
    (R.mechanism ℓ hℓ).selectionProb i hnm past D r <
      (R.mechanism ℓ hℓ).selectionProb i hnm past D (Function.update r s (D.b s)) := by
  obtain ⟨B, hBneg, hBrow, hB⟩ := R.slope _ hnm (Fin.natAdd n s) i
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := s.isLt; omega⟩
  have hprob : IsProbabilityMeasure D.law := by unfold Belief.law; infer_instance
  set b := D.b s with hb
  let L : (Fin (k + 1) → RoundData i) → Losses N (n + (k + 1)) := upcoming ℓ past r
  let C : (Fin (k + 1) → RoundData i) → ℝ := fun x ↦ B (L x)
  let g : RoundData i → ℝ := fun v ↦ (ℓ b v.1 : ℝ) - ℓ (r s) v.1
  have hdiff : ∀ x, R.p _ (upcoming ℓ past (Function.update r s b) x) i -
      R.p _ (upcoming ℓ past r x) i = g (x s) * C x := by
    intro x
    rw [upcoming_update_report, hB _ (upcoming_inCube _ _ _ _) _ (ℓ b (x s).1).2]
    have : upcoming ℓ past r x (Fin.natAdd n s) i = ℓ (r s) (x s).1 := by
      simp [upcoming, lossesOf, completeRound]
    rw [this]; simp only [g, C, L]; ring
  have hCneg : ∀ x, C x < 0 := fun x ↦ hBneg _ (upcoming_inCube _ _ _ _)
  have hCrow : ∀ x v, C (Function.update x s v) = C x := by
    intro x v
    obtain ⟨w, hw⟩ := upcoming_update_data ℓ past r x s v
    simp only [C, L, hw, hBrow]
  have hCeq : ∀ x, C x = R.p _ ((L x).set (Fin.natAdd n s) i 1) i -
      R.p _ ((L x).set (Fin.natAdd n s) i 0) i := by
    intro x
    rw [hB _ (upcoming_inCube _ _ _ _) 1 (by simp), hB _ (upcoming_inCube _ _ _ _) 0 (by simp)]
    ring
  have hset : ∀ y : ℝ, Measurable fun x ↦ (L x).set (Fin.natAdd n s) i y := by
    intro y
    have hL : Measurable L := measurable_upcoming hℓ past r
    refine Measurable.of_eval fun u ↦ Measurable.of_eval fun j ↦ ?_
    by_cases hu : u = Fin.natAdd n s
    · subst hu
      by_cases hj : j = i
      · subst hj; simp [Losses.set]
      · simp only [Losses.set, Function.update_self, Function.update_of_ne hj]
        fun_prop
    · simp only [Losses.set, Function.update_of_ne hu]
      fun_prop
  have hCm : Measurable C := by
    have : C = fun x ↦ _ := funext hCeq
    rw [this]
    exact ((R.measurable _ hnm i).comp (hset 1)).sub ((R.measurable _ hnm i).comp (hset 0))
  have hCb : ∀ x, ‖C x‖ ≤ 1 := by
    intro x
    have hc : ∀ y ∈ Set.Icc (0 : ℝ) 1, ((L x).set (Fin.natAdd n s) i y).InCube := by
      intro y hy u j
      by_cases hu : u = Fin.natAdd n s
      · subst hu
        by_cases hj : j = i
        · subst hj; simpa [Losses.set] using hy
        · simpa [Losses.set, hj] using upcoming_inCube ℓ past r x _ j
      · simpa [Losses.set, hu] using upcoming_inCube ℓ past r x u j
    have h1 := R.nonneg _ hnm _ (hc 1 (by simp)) i
    have h0 := R.nonneg _ hnm _ (hc 0 (by simp))
    have h2 := R.sum_one _ hnm _ (hc 0 (by simp))
    have h3 := Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)
    rw [Real.norm_of_nonpos (hCneg x).le, hCeq]
    linarith
  -- separate round `s` from the other rounds
  let μ : Fin (k + 1) → Measure (RoundData i) := fun u ↦ (D u : Measure (RoundData i))
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ RoundData i) s
  have hmp : MeasurePreserving e D.law ((μ s).prod (Measure.pi fun j ↦ μ (s.succAbove j))) :=
    measurePreserving_piFinSuccAbove μ s
  let c : (Fin k → RoundData i) → ℝ := fun y ↦ C (s.insertNth (0, fun _ ↦ 0) y)
  have hcC : ∀ x, C x = c (e x).2 := by
    intro x
    have : s.insertNth (0, fun _ ↦ 0) (e x).2 = Function.update x s (0, fun _ ↦ 0) := by
      funext u
      refine Fin.succAboveCases s ?_ (fun u ↦ ?_) u
      · simp
      · simp [e, MeasurableEquiv.piFinSuccAbove, Fin.insertNthEquiv, Fin.removeNth]
    simp only [c, this, hCrow]
  have hcm : Measurable c := by
    refine hCm.comp (Measurable.of_eval fun u ↦ ?_)
    refine Fin.succAboveCases s ?_ (fun u ↦ ?_) u
    · simp
    · simp only [Fin.insertNth_apply_succAbove]; exact measurable_pi_apply _
  have hcneg : ∀ y, c y < 0 := fun y ↦ hCneg _
  have key : ∫ x, g (x s) * C x ∂D.law =
      (∫ v, g v ∂μ s) * ∫ y, c y ∂(Measure.pi fun j ↦ μ (s.succAbove j)) := by
    rw [← integral_prod_mul, ← hmp.integral_comp' (g := fun z ↦ g z.1 * c z.2)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [hcC]
    rfl
  have hg : ∫ v, g v ∂μ s < 0 := by
    rw [integral_loss_sub (D s) ℓ b (r s) rfl]
    linarith [hℓ b (r s) (Ne.symm hs)]
  have hcint : ∫ y, c y ∂(Measure.pi fun j ↦ μ (s.succAbove j)) < 0 := by
    have hi : Integrable (fun y ↦ -c y) (Measure.pi fun j ↦ μ (s.succAbove j)) :=
      Integrable.of_bound (C := 1) hcm.neg.aestronglyMeasurable
        (.of_forall fun y ↦ by rw [norm_neg]; exact hCb _)
    have : 0 < ∫ y, -c y ∂(Measure.pi fun j ↦ μ (s.succAbove j)) := by
      rw [integral_pos_iff_support_of_nonneg (fun y ↦ by simpa using (hcneg y).le) hi]
      have : Function.support (fun y ↦ -c y) = Set.univ := by
        ext y; simp [(hcneg y).ne]
      rw [this]; simp
    rw [integral_neg] at this
    linarith
  have hfin := mul_pos_of_neg_of_neg hg hcint
  rw [← key] at hfin
  have hsub := integral_sub (R.integrable hℓ hnm past D (Function.update r s b))
    (R.integrable hℓ hnm past D r)
  simp only [hdiff] at hsub
  rw [hsub] at hfin
  exact sub_pos.1 hfin

/-- The mechanism of a rule is Online IC-BI. -/
theorem Rule.onlineICBI (R : Rule N T) {ℓ : Loss} (hℓ : ℓ.StrictlyProper) :
    (R.mechanism ℓ hℓ).OnlineICBI := by
  intro i n m hnm past D r hr
  classical
  -- induction on the number of dishonest reports
  suffices H : ∀ (k : ℕ) (r : Fin m → unitInterval),
      (Finset.univ.filter fun s ↦ r s ≠ D.b s).card = k + 1 →
      (R.mechanism ℓ hℓ).selectionProb i hnm past D r <
        (R.mechanism ℓ hℓ).selectionProb i hnm past D D.b by
    obtain ⟨s, hs⟩ := Function.ne_iff.1 hr
    have : 0 < (Finset.univ.filter fun s ↦ r s ≠ D.b s).card :=
      Finset.card_pos.2 ⟨s, by simpa using hs⟩
    exact H _ r (Nat.succ_pred_eq_of_pos this).symm
  intro k
  induction k with
  | zero =>
    intro r h
    obtain ⟨s, hs⟩ := Finset.card_eq_one.1 h
    have hs' : r s ≠ D.b s := by
      have : s ∈ Finset.univ.filter fun s ↦ r s ≠ D.b s := by rw [hs]; simp
      simpa using this
    have h1 := R.correct_one hℓ hnm past D r s hs'
    have : Function.update r s (D.b s) = D.b := by
      funext u
      by_cases hu : u = s
      · subst hu; simp
      · rw [Function.update_of_ne hu]
        by_contra hc
        have : u ∈ Finset.univ.filter fun s ↦ r s ≠ D.b s := by simpa using hc
        rw [hs] at this
        exact hu (by simpa using this)
    rwa [this] at h1
  | succ k ih =>
    intro r h
    obtain ⟨s, hs⟩ : (Finset.univ.filter fun s ↦ r s ≠ D.b s).Nonempty :=
      Finset.card_pos.1 (by omega)
    have hs' : r s ≠ D.b s := by simpa using hs
    refine (R.correct_one hℓ hnm past D r s hs').trans (ih _ ?_)
    have : (Finset.univ.filter fun u ↦ Function.update r s (D.b s) u ≠ D.b u) =
        (Finset.univ.filter fun u ↦ r u ≠ D.b u).erase s := by
      ext u
      by_cases hu : u = s
      · subst hu; simp
      · simp [hu]
    rw [this, Finset.card_erase_of_mem hs, h]
    rfl

end HonestForecasters
