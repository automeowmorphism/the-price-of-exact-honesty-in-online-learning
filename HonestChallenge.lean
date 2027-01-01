module

public import Mathlib

/-!
# Honest forecasters

We consider full-information mechanisms that select one expert in each round. A
history of `n` rounds determines the distribution of the next selection, including
the final selection after all `T` rounds. A randomized mapping is represented by its
Borel measurable choice probabilities. Online IC-BI requires that truthful reports
strictly maximize an expert's probability of selection after any specified future round.

We bound the expected belief regret against an oblivious adversary.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory

namespace HonestForecasters

/-! ## Reports and losses -/

/-- The loss of a probability report for a binary outcome. -/
abbrev Loss := unitInterval → Fin 2 → unitInterval

/-- The expected loss of report `r` when the probability of outcome `1` is `b`. -/
def Loss.expected (ℓ : Loss) (b r : unitInterval) : ℝ :=
  (1 - (b : ℝ)) * (ℓ r 0 : ℝ) + (b : ℝ) * (ℓ r 1 : ℝ)

/-- Reporting one's belief uniquely minimizes expected loss. -/
def Loss.StrictlyProper (ℓ : Loss) : Prop :=
  ∀ b r : unitInterval, b ≠ r → ℓ.expected b b < ℓ.expected b r

/-- The difference `ℓ(3/4, 0) - ℓ(1/4, 0)` in the lower bound. -/
def Loss.delta (ℓ : Loss) : ℝ :=
  (ℓ ⟨3 / 4, by norm_num [unitInterval]⟩ 0 : ℝ) -
    (ℓ ⟨1 / 4, by norm_num [unitInterval]⟩ 0 : ℝ)

/-! ## Online mechanisms -/

/-- The reports of all experts in one round and its outcome. -/
abbrev Round (N : ℕ) := (Fin N → unitInterval) × Fin 2

/-- A history of `n` completed rounds. -/
abbrev History (N n : ℕ) := Fin n → Round N

/-- An online mechanism assigns a distribution over experts to each history.
Each choice probability is Borel measurable in the history so that averaging it
under any belief gives a genuine probability. -/
structure Mechanism (N T : ℕ) where
  choice : {n : ℕ} → n ≤ T → History N n → Convexity.StdSimplex ℝ (Fin N)
  measurable : ∀ {n : ℕ} (hn : n ≤ T) (i : Fin N),
    Measurable (fun h : History N n ↦ (choice hn h).weights i)

variable {N T n m : ℕ}

/-- The probability that `M` selects expert `i` after history `h`. -/
def Mechanism.p (M : Mechanism N T) (i : Fin N) (hn : n ≤ T)
    (h : History N n) : ℝ :=
  (M.choice hn h).weights i

/-! ## Belief independence and honesty -/

/-- The outcome and the reports of all experts other than `i` in one round. -/
abbrev RoundData (i : Fin N) :=
  Fin 2 × ({j : Fin N // j ≠ i} → unitInterval)

/-- Expert `i`'s joint distribution in each of `m` upcoming rounds. -/
abbrev Belief (i : Fin N) (m : ℕ) :=
  Fin m → ProbabilityMeasure (RoundData i)

/-- The product law of the `m` upcoming rounds. -/
def Belief.law {i : Fin N} (D : Belief i m) : Measure (Fin m → RoundData i) :=
  Measure.pi (fun s : Fin m ↦ (D s : Measure (RoundData i)))

/-- The probability of outcome `1` under the round law `D s`. -/
def Belief.b {i : Fin N} (D : Belief i m) (s : Fin m) : unitInterval :=
  ⟨(D s : Measure (RoundData i)).real {x | x.1 = 1},
    measureReal_nonneg, measureReal_le_one⟩

/-- Insert expert `i`'s report into the reports of the other experts. -/
def completeRound (i : Fin N) (r : unitInterval) (x : RoundData i) : Round N :=
  ((fun j ↦ if h : j = i then r else x.2 ⟨j, h⟩), x.1)

/-- The probability of selecting `i` after the fixed past and `m` further rounds
drawn from `D`, when `i` makes the reports `r`. -/
def Mechanism.selectionProb (M : Mechanism N T) (i : Fin N) (hnm : n + m ≤ T)
    (past : History N n) (D : Belief i m) (r : Fin m → unitInterval) : ℝ :=
  ∫ x, M.p i hnm (Fin.append past (fun s ↦ completeRound i (r s) (x s))) ∂D.law

/-- Truthful reports strictly maximize the probability of selection after
`n + m` rounds. The past is arbitrary and may have probability zero or contain
dishonest reports by `i`. -/
def Mechanism.OnlineICBI (M : Mechanism N T) : Prop :=
  ∀ (i : Fin N) (n m : ℕ) (hnm : n + m ≤ T) (past : History N n)
    (D : Belief i m) (r : Fin m → unitInterval),
    r ≠ D.b →
      M.selectionProb i hnm past D D.b > M.selectionProb i hnm past D r

/-! ## Expected belief regret -/

/-- An oblivious adversary fixes every expert's probability of outcome `1` and the
outcome of every round in advance. -/
structure Adversary (N T : ℕ) where
  b : Fin N → Fin T → unitInterval
  o : Fin T → Fin 2

/-- The first `t` rounds when every expert reports truthfully. -/
def Adversary.past (a : Adversary N T) (t : Fin T) : History N t.val :=
  fun s ↦ (fun j ↦ a.b j (s.castLE t.isLt.le), a.o (s.castLE t.isLt.le))

/-- The expected total loss of playing the selected expert's report, minus the
total loss of the best expert in hindsight. -/
def regret (ℓ : Loss) (hN : 2 ≤ N) (M : Mechanism N T)
    (a : Adversary N T) : ℝ :=
  (∑ t : Fin T, ∑ j : Fin N,
    M.p j t.isLt.le (a.past t) * (ℓ (a.b j t) (a.o t) : ℝ)) -
    (Finset.univ : Finset (Fin N)).inf'
      ⟨⟨0, Nat.zero_lt_of_lt hN⟩, Finset.mem_univ _⟩
      (fun j ↦ ∑ t : Fin T, (ℓ (a.b j t) (a.o t) : ℝ))

/-! ## Regret bounds -/

/-- An Online IC-BI mechanism with a uniform upper bound on expected belief regret. -/
theorem upper_bound (ℓ : Loss) (hℓ : ℓ.StrictlyProper)
    (N T : ℕ) (hN : 2 ≤ N) (hT : 1 ≤ T) :
    ∃ M : Mechanism N T, M.OnlineICBI ∧
      ∀ a : Adversary N T,
        regret ℓ hN M a ≤
          300 * Real.sqrt ((T : ℝ) * Real.log (2 * (T : ℝ))) * Real.log N := by
  sorry

/-- A single constant gives a `√T (log N)^(3/2)` regret upper bound for all
strictly proper losses, all `N ≥ 2` and all `T ≥ 1`. -/
theorem uniform_upper_bound :
    ∃ C : ℝ, ∀ ℓ : Loss, ℓ.StrictlyProper →
      ∀ (N T : ℕ) (hN : 2 ≤ N), 1 ≤ T →
        ∃ M : Mechanism N T, M.OnlineICBI ∧
          ∀ a : Adversary N T,
            regret ℓ hN M a ≤
              C * Real.sqrt (T : ℝ) * (Real.log (N : ℝ)) ^ (3 / 2 : ℝ) := by
  sorry

/-- The loss difference is positive, and every Online IC-BI mechanism incurs at least
the stated regret against some adversary. -/
theorem lower_bound (ℓ : Loss) (hℓ : ℓ.StrictlyProper) :
    0 < ℓ.delta ∧
      ∀ (N T : ℕ) (hN : 2 ≤ N), 1 ≤ T →
        ∀ M : Mechanism N T, M.OnlineICBI →
          ∃ a : Adversary N T,
            ℓ.delta / 2304 * min (T : ℝ) (Real.sqrt T * Real.log N) ≤
              regret ℓ hN M a := by
  sorry

/-- No positive constant gives a uniform `√(NT)` lower bound for all sufficiently
large `N` and all `T ≥ T₀(N)`. The choice `T₀(N) = N` is a special case. -/
theorem no_sqrt_NT_lower_bound (T₀ : ℕ → ℕ) (ℓ : Loss) (hℓ : ℓ.StrictlyProper) :
    ¬ ∃ c : ℝ, 0 < c ∧
      ∀ᶠ N in (atTop : Filter ℕ),
        ∀ (hN : 2 ≤ N) (T : ℕ), T₀ N ≤ T →
          ∀ M : Mechanism N T, M.OnlineICBI →
            ∃ a : Adversary N T,
              c * Real.sqrt ((N : ℝ) * (T : ℝ)) ≤ regret ℓ hN M a := by
  sorry

end HonestForecasters
