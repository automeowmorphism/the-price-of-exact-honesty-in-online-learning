module

public import Honest.Binary

/-!
# The limit of finer and finer grids
-/

@[expose] public section

noncomputable section

open Filter

namespace HonestForecasters

variable {N T : ℕ}

/-- Selection probabilities on binary histories. The effect of a bit of `i` on its probability
does not depend on the other bits of that round. -/
structure Kernel (N T : ℕ) where
  P : (n : ℕ) → Fin N → (Fin n → Row N) → ℝ
  nonneg : ∀ n ≤ T, ∀ i b, 0 ≤ P n i b
  sum_one : ∀ n ≤ T, ∀ b, ∑ i, P n i b = 1
  dif_eq : ∀ n ≤ T, ∀ i b s a a', dif (P n i) i b s a = dif (P n i) i b s a'

theorem tendsto_ebd {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (n : ℕ) :
    Tendsto (fun m ↦ ebd (φ m) n) atTop (nhds 0) := by
  unfold ebd
  have h1 : Tendsto (fun m ↦ (2 * φ m : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp hφ).const_mul_atTop (by norm_num)
  exact tendsto_const_nhds.div_atTop h1

/-- The probabilities on finer grids have a limit along a subsequence. -/
theorem exists_kernel {A : Mechanism N T} (hA : A.OnlineICBI) :
    ∃ (K : Kernel N T) (φ : ℕ → ℕ), (∀ m, 0 < φ m) ∧
      ∀ n (hn : n ≤ T) i b, Tendsto (fun m ↦ PM A (φ m) i hn b) atTop (nhds (K.P n i b)) := by
  let I := Σ n : Fin (T + 1), Fin N × (Fin n → Row N)
  let x : ℕ → I → ℝ := fun m q ↦ PM A (m + 1) q.2.1 (Nat.lt_succ_iff.1 q.1.2) q.2.2
  have hx : ∀ m, x m ∈ Set.univ.pi fun _ : I ↦ Set.Icc (0 : ℝ) 1 := fun m q _ ↦
    PM_mem (Nat.succ_pos m) _ _ _
  obtain ⟨y, -, ψ, hψ, hlim⟩ :=
    (isCompact_univ_pi fun _ : I ↦ isCompact_Icc).tendsto_subseq hx
  rw [tendsto_pi_nhds] at hlim
  let P : (n : ℕ) → Fin N → (Fin n → Row N) → ℝ := fun n i b ↦
    if h : n ≤ T then y ⟨⟨n, Nat.lt_succ_iff.2 h⟩, i, b⟩ else 0
  have hP : ∀ n (hn : n ≤ T) i b,
      Tendsto (fun m ↦ PM A (ψ m + 1) i hn b) atTop (nhds (P n i b)) := by
    intro n hn i b
    simp only [P, hn, dite_true]
    exact hlim ⟨⟨n, Nat.lt_succ_iff.2 hn⟩, i, b⟩
  have hφ : Tendsto (fun m ↦ ψ m + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hψ.tendsto_atTop
  refine ⟨⟨P, fun n hn i b ↦ ?_, fun n hn b ↦ ?_, fun n hn i b s a a' ↦ ?_⟩, fun m ↦ ψ m + 1,
    fun m ↦ Nat.succ_pos _, hP⟩
  · exact ge_of_tendsto' (hP n hn i b) fun m ↦ (PM_mem (Nat.succ_pos _) i hn b).1
  · have h1 := tendsto_finsetSum Finset.univ fun i _ ↦ hP n hn i b
    simp only [sum_PM (Nat.succ_pos _)] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · have h1 : ∀ a, Tendsto (fun m ↦ dif (PM A (ψ m + 1) i hn) i b s a) atTop
        (nhds (dif (P n i) i b s a)) := fun a ↦ (hP n hn i _).sub (hP n hn i _)
    have h2 : Tendsto (fun m ↦ dif (PM A (ψ m + 1) i hn) i b s a -
        dif (PM A (ψ m + 1) i hn) i b s a') atTop (nhds 0) :=
      squeeze_zero_norm (fun m ↦ abs_dif_sub_le hA (Nat.succ_pos _) i hn b s a a')
        (tendsto_ebd hφ n)
    exact sub_eq_zero.1 (tendsto_nhds_unique ((h1 a).sub (h1 a')) h2)

end HonestForecasters
