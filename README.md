# Regret bounds for exactly truthful online learning from forecasters

[Paper](paper.pdf) · [Lean statements](HonestChallenge.lean) · [Lean proof](Honest)

> This is an experiment with AI, mostly for learning. AI wrote the statements and proofs.

**Problem** ([Junpei Komiyama, Nishant Mehta and Ali Mortazavi, 2025](https://arxiv.org/abs/2502.11483), Section 6): in each of T rounds, N forecasters report a probability for an event, and an algorithm follows one of them, chosen at random by looking at the past. Forecasters want to be followed. Suppose that at any time, whatever happened before, reporting its true beliefs gives a forecaster a strictly higher chance of being followed later than any other reports, as long as it believes that rounds are independent. How much more must the algorithm lose, on average, than the best forecaster? This difference is called the regret.

**Answer:** for a fixed strictly proper loss and T ≥ (log N)², every such algorithm has regret at least a constant times √T · log N in the worst case. Some such algorithm has regret at most a constant times √T · (log N)^(3/2) in every case. The factor √(log N) between the two bounds remains open.

## Details

- **Constants:** the constant in the upper bound is the same for all losses, N and T, but we have not computed it. A simpler algorithm has regret at most 300 √(T log(2T)) · log N. The constant in the lower bound depends on the loss.
- **Comparison with the question:** the authors conjecture that the regret must grow at least like √(NT). As we read it, this does not agree with our upper bound, but we may have misread a definition or an assumption. Their theorems are not affected.
- **What it does not say:** the algorithms know T in advance, and we do not claim that they can be computed efficiently. The lower bound is for algorithms that play the report of the forecaster they follow.
- **Known before:** the authors gave the first such algorithm whose regret per round tends to 0. Its regret is at most of order √(TN) · log T for T ≥ N. Without the condition on honest reports, the smallest possible regret is of order √(T log N) for T ≥ log N. We found no earlier answer, but could not search everywhere.
- **In Lean:** both upper bounds, the lower bound and the comparison with √(NT), with nothing assumed beyond Lean's standard axioms. The bound without the condition on honest reports is cited, not formalized.
- **Written by:** GPT-6.3 Astra and Claude Opus 5.6. The paper says what each contributed. Not peer reviewed.

## Checking the Lean proof

[`HonestChallenge.lean`](HonestChallenge.lean) holds only the definitions and the statements, so that is the file to read. To build the proof:

    lake exe cache get
    lake build

To check that the proof matches the challenge file and uses only the standard axioms (needs `bubblewrap`):

    lake comparator --config comparator.json

If you're working on this problem, know of earlier work, or spot an error, please open an issue. Released under the [Apache 2.0 licence](LICENSE).
