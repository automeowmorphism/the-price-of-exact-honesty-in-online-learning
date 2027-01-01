module

public import Honest.Honesty
public import Honest.Sensitivity

/-!
# From adversaries to independent rounds

If no adversary causes more than a given regret, neither do independent rounds.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped unitInterval

namespace HonestForecasters

variable {N T : ℕ} {X : Type*}

/-- The average of `g` under the weights `ν`. -/
def avg (ν : X →₀ ℝ) (g : X → ℝ) : ℝ := ν.sum fun x c ↦ c * g x

/-- Independent rounds: the past of a round is independent of that round. -/
theorem ml_past {t : ℕ} (G : (Fin t → X) → ℝ) (g : X → ℝ) {T : ℕ} (ht : t < T)
    {μ : Fin T → X →₀ ℝ} (hμ : ∀ s, IsProb (μ s)) :
    ml T (fun h ↦ G (fun s ↦ h (s.castLE ht.le)) * g (h ⟨t, ht⟩)) μ =
      ml t G (fun s ↦ μ (s.castLE ht.le)) * avg (μ ⟨t, ht⟩) g := by
  induction t generalizing T with
  | zero =>
    obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 ht)
    have h1 : ∀ x : X, ml T (fun h : Fin T → X ↦ G (fun s ↦ (Fin.cons x h : Fin (T + 1) → X)
        (s.castLE ht.le)) * g ((Fin.cons x h : Fin (T + 1) → X) ⟨0, ht⟩)) (Fin.tail μ) =
        G Fin.elim0 * g x := by
      intro x
      rw [← ml_const_prob (G Fin.elim0 * g x) (fun s ↦ hμ s.succ)]
      refine congrArg (fun F ↦ ml T F _) (funext fun h ↦ ?_)
      congr 1
      exact congrArg G (Subsingleton.elim _ _)
    rw [ml_succ]
    simp only [h1]
    rw [avg, Finsupp.mul_sum]
    refine Finsupp.sum_congr fun x _ ↦ ?_
    simp only [ml, MultilinearMap.constOfIsEmpty_apply]
    exact mul_left_comm _ _ _
  | succ t ih =>
    obtain ⟨T, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt ht)
    rw [ml_succ, ml_succ, avg, Finsupp.sum_mul]
    refine Finsupp.sum_congr fun x _ ↦ ?_
    have h1 := ih (fun h ↦ G (Fin.cons x h)) (Nat.lt_of_succ_lt_succ ht)
      (μ := Fin.tail μ) fun s ↦ hμ s.succ
    have h2 : ∀ h : Fin T → X, (fun s : Fin (t + 1) ↦ (Fin.cons x h : Fin (T + 1) → X)
        (s.castLE ht.le)) =
        Fin.cons x fun s : Fin t ↦ h (s.castLE (Nat.lt_of_succ_lt_succ ht).le) := by
      intro h
      funext s
      refine Fin.cases rfl (fun s ↦ rfl) s
    simp only [h2]
    rw [mul_assoc]
    exact congrArg (_ * ·) h1

/-- The loss of expert `j` in a round. -/
def ls (ℓ : Loss) (j : Fin N) (x : Round N) : ℝ := ℓ (x.1 j) x.2

/-- Bounded regret against all adversaries bounds the regret on independent rounds. -/
theorem regret_avg {ℓ : Loss} {hN : 2 ≤ N} {A : Mechanism N T} {R : ℝ}
    (hR : ∀ a, regret ℓ hN A a ≤ R) {Λ : Round N →₀ ℝ} (hΛ : IsProb Λ) (J : Fin N) :
    ∑ t : Fin T, (∑ i, ml t (A.p i t.isLt.le) (fun _ ↦ Λ) * avg Λ (ls ℓ i) - avg Λ (ls ℓ J)) ≤
      R := by
  have h1 : ∀ h : Fin T → Round N, ∑ t : Fin T,
      (∑ i, 1 * (A.p i t.isLt.le (fun s ↦ h (s.castLE t.isLt.le)) * ls ℓ i (h ⟨t, t.isLt⟩)) +
        (-1) * (1 * ls ℓ J (h ⟨t, t.isLt⟩))) ≤ R := by
    intro h
    let a : Adversary N T := ⟨fun j t ↦ (h t).1 j, fun t ↦ (h t).2⟩
    have h2 := hR a
    have h3 := Finset.inf'_le (s := Finset.univ) (fun j ↦ ∑ t : Fin T, (ℓ (a.b j t) (a.o t) : ℝ))
      (Finset.mem_univ J)
    rw [regret] at h2
    rw [Finset.sum_add_distrib]
    simp only [one_mul, neg_one_mul, Finset.sum_neg_distrib]
    change ∑ t : Fin T, ∑ i, A.p i t.isLt.le (a.past t) * (ℓ (a.b i t) (a.o t) : ℝ) +
      -∑ t : Fin T, (ℓ (a.b J t) (a.o t) : ℝ) ≤ R
    linarith
  have hpr : ∀ _ : Fin T, IsProb Λ := fun _ ↦ hΛ
  have h2 := ml_mono h1 hpr
  rw [ml_const_prob R hpr] at h2
  refine le_trans (le_of_eq ?_) h2
  have h3 := ml_sum (Finset.univ : Finset (Fin T)) (fun _ ↦ 1)
    (fun t h ↦ (∑ i, 1 * (A.p i t.isLt.le (fun s ↦ h (s.castLE t.isLt.le)) *
      ls ℓ i (h ⟨t, t.isLt⟩)) + (-1) * (1 * ls ℓ J (h ⟨t, t.isLt⟩)))) fun _ ↦ Λ
  simp only [one_mul] at h3 ⊢
  rw [h3]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have h4 := ml_past (t := t) (fun _ ↦ 1) (ls ℓ J) t.isLt hpr
  have h5 := fun i ↦ ml_past (t := t) (A.p i t.isLt.le) (ls ℓ i) t.isLt hpr
  have h6 := ml_sum (Finset.univ : Finset Bool) (fun b ↦ if b then 1 else -1)
    (fun b h ↦ if b then ∑ i, 1 * (A.p i t.isLt.le (fun s ↦ h (s.castLE t.isLt.le)) *
      ls ℓ i (h ⟨t, t.isLt⟩)) else 1 * ls ℓ J (h ⟨t, t.isLt⟩)) fun _ ↦ Λ
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, one_mul] at h6
  rw [h6]
  have h7 := ml_sum (Finset.univ : Finset (Fin N)) (fun _ ↦ 1) (fun i h ↦
    A.p i t.isLt.le (fun s ↦ h (s.castLE t.isLt.le)) * ls ℓ i (h ⟨t, t.isLt⟩)) fun _ ↦ Λ
  simp only [one_mul] at h7
  rw [h7]
  simp only [one_mul] at h4
  rw [h4, ml_const_prob 1 (fun _ ↦ hΛ), one_mul]
  simp only [h5]
  ring

/-! ## The loss of an expert under the hard distribution -/

theorem avg_single (x : X) (g : X → ℝ) : avg (Finsupp.single x 1) g = g x := by
  simp [avg]

theorem avg_add (ν ν' : X →₀ ℝ) (g : X → ℝ) : avg (ν + ν') g = avg ν g + avg ν' g :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

theorem avg_smul (a : ℝ) (ν : X →₀ ℝ) (g : X → ℝ) : avg (a • ν) g = a * avg ν g := by
  rw [avg, Finsupp.sum_smul_index' fun _ ↦ zero_mul _, avg, Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ ↦ by rw [smul_eq_mul, mul_assoc]

theorem avg_sum {κ : Type*} (S : Finset κ) (ν : κ → X →₀ ℝ) (g : X → ℝ) :
    avg (∑ k ∈ S, ν k) g = ∑ k ∈ S, avg (ν k) g := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [avg]
  | insert k S hk ih => rw [Finset.sum_insert hk, Finset.sum_insert hk, avg_add, ih]

/-- The average loss of a random report for the bit `b` when the outcome is zero. -/
def Lo (ℓ : Loss) (M : ℕ) (b : Bool) : ℝ :=
  ∑ k ∈ Finset.range M, 1 / (M : ℝ) * ℓ (gp M (cen b) k) 0

theorem avg_rho (ℓ : Loss) {M : ℕ} (hM : 0 < M) (a : Row N) (j : Fin N) :
    avg (rho M a) (ls ℓ j) = Lo ℓ M (a j) := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [rho_eq hM a j]
  simp only [avg_sum, avg_smul, avg_single]
  have h : ∀ (ks : Fin N → Fin M) k, ls ℓ j (rd j (gp M (cen (a j)) k) (rep M a ks) 0) =
      ℓ (gp M (cen (a j)) k) 0 := fun ks k ↦ by simp [ls, rd]
  simp only [h]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, ← mul_assoc, mul_one_div_cancel (pow_ne_zero _ hM'), one_mul]
  rfl

theorem avg_bind {M : ℕ} (ν : Row N →₀ ℝ) (g : Round N → ℝ) :
    avg (bind (rho M) ν) g = ∑ a, ν a * avg (rho M a) g := by
  rw [bind, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ fun a ↦ zero_smul ℝ (rho M a),
    avg_sum]
  simp only [avg_smul]

theorem isProb_bind {M : ℕ} (hM : 0 < M) {ν : Row N →₀ ℝ} (hν : IsProb ν) :
    IsProb (bind (rho M) ν) := by
  constructor
  · intro x
    rw [bind, Finsupp.linearCombination_apply,
      Finsupp.sum_fintype _ _ fun a ↦ zero_smul ℝ (rho M a), sum_apply]
    exact Finset.sum_nonneg fun a _ ↦ by
      rw [smul_apply, smul_eq_mul]
      exact mul_nonneg (hν.nonneg a) ((isProb_rho hM a).nonneg x)
  · have h := avg_bind (M := M) ν fun _ ↦ 1
    have h1 := hν.mass
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl] at h1
    simp only [avg, mul_one] at h
    rw [h]
    simp only [(isProb_rho hM _).mass, mul_one]
    exact h1

theorem sum_rowlaw_mul (x : Fin N → ℝ) (j : Fin N) (F : Bool → ℝ) :
    ∑ a, rowlaw x a * F (a j) = x j * F true + (1 - x j) * F false := by
  have h1 := sum_update j fun a : Row N ↦ rowlaw x a * F (a j)
  have h2 := sum_update j fun a : Row N ↦ rowlaw x a
  rw [sum_rowlaw] at h2
  have h3 : ∀ (a : Row N) b, rowlaw x (Function.update a j b) =
      bern (x j) b * ∏ i ∈ Finset.univ.erase j, bern (x i) (a i) := fun a b ↦ by
    have := prod_bern_update x j (x j) a b
    rwa [Function.update_eq_self] at this
  simp only [h3, Function.update_self, Fintype.sum_bool, bern_true, bern_false] at h1 h2
  have h4 : ∑ a : Row N, ∏ i ∈ Finset.univ.erase j, bern (x i) (a i) = 2 := by
    simp only [← add_mul, add_sub_cancel, one_mul] at h2
    rw [h2]; norm_num
  have h5 : ∑ a : Row N, (x j * (∏ i ∈ Finset.univ.erase j, bern (x i) (a i)) * F true +
      (1 - x j) * (∏ i ∈ Finset.univ.erase j, bern (x i) (a i)) * F false) =
      2 * (x j * F true + (1 - x j) * F false) := by
    rw [← h4, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [h5, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat] at h1
  linarith

theorem sum_rl_mul (p : Fin N → ℝ) (S : Fin N → Bool) (c : ℝ) (j : Fin N) (F : Bool → ℝ) :
    ∑ a, rl p S c a * F (a j) = p j * F true + (1 - p j) * F false := by
  have h : ∀ a, rl p S c a * F (a j) = 1 / 2 * (rowlaw (xg p S c true) a * F (a j)) +
      1 / 2 * (rowlaw (xg p S c false) a * F (a j)) := fun a ↦ by
    simp only [rl, Fintype.sum_bool, add_apply, smul_apply, smul_eq_mul]
    ring
  simp only [h]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum_rowlaw_mul, sum_rowlaw_mul]
  simp only [xg, sgn, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem isProb_rl {p : Fin N → ℝ} {S : Fin N → Bool} {c : ℝ}
    (h : ∀ g j, xg p S c g j ∈ Set.Icc (0 : ℝ) 1) : IsProb (rl p S c) := by
  constructor
  · intro a
    simp only [rl, sum_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_nonneg fun g _ ↦
      mul_nonneg (by norm_num) ((isProb_rowlaw (h g)).nonneg a)
  · rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    by_cases hN : Nonempty (Fin N)
    · have := sum_rl_mul p S c hN.some fun _ ↦ 1
      simpa using this
    · have h1 : ∀ x : Fin N → ℝ, ∑ a, rowlaw x a = 1 := sum_rowlaw
      simp only [rl, sum_apply, smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, h1]
      norm_num

theorem delta_pos {ℓ : Loss} (hℓ : ℓ.StrictlyProper) : 0 < ℓ.delta :=
  sub_pos.2 (hℓ.strictMono_zero (Subtype.mk_lt_mk.2 (by norm_num)))

theorem delta_le {ℓ : Loss} (hℓ : ℓ.StrictlyProper) {M : ℕ} (hM : 0 < M) :
    ℓ.delta ≤ Lo ℓ M false - Lo ℓ M true := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have mono : ∀ b r : unitInterval, (b : ℝ) ≤ r → (ℓ b 0 : ℝ) ≤ ℓ r 0 := fun b r h ↦ by
    rcases h.eq_or_lt with h | h
    · rw [Subtype.ext h]
    · exact (hℓ.strictMono_zero (Subtype.coe_lt_coe.1 h)).le
  rw [Lo, Lo, ← Finset.sum_sub_distrib]
  have h1 : ℓ.delta = ∑ _k ∈ Finset.range M, 1 / (M : ℝ) * ℓ.delta := by
    simp; field_simp
  rw [h1]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk' := (Finset.mem_range.1 hk).le
  have hk'' : (k : ℝ) ≤ M := by exact_mod_cast hk'
  have h2 : (k : ℝ) / (8 * M) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have h2' : (0 : ℝ) ≤ k / (8 * M) := by positivity
  rw [← mul_sub]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine sub_le_sub (mono _ _ ?_) (mono _ _ ?_)
  · rw [gp_val hM (cen_mem _).1 (by linarith [(cen_mem false).2]) hk']
    simp only [cen, Bool.false_eq_true, ite_false]; linarith
  · rw [gp_val hM (cen_mem _).1 (by linarith [(cen_mem true).2]) hk']
    simp only [cen, ite_true]; linarith

end HonestForecasters
