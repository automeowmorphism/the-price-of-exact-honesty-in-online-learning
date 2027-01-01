module

public import Honest.Proper
public import Honest.WeakHonesty

/-!
# Reduction to binary histories

A bit equal to one stands for a random report in `[1/8, 1/4]`, a bit equal to zero for one in
`[3/4, 7/8]`, and all outcomes are zero.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N T n M : ℕ}

/-- The bits of one round. -/
abbrev Row (N : ℕ) := Fin N → Bool

/-- The left end of the interval of a bit. -/
def cen (a : Bool) : ℝ := if a then 1 / 8 else 3 / 4

theorem cen_mem (a : Bool) : 0 ≤ cen a ∧ cen a ≤ 3 / 4 := by
  cases a <;> norm_num [cen]

/-- The reports with grid indices `ks`. -/
def rep (M : ℕ) (a : Row N) (ks : Fin N → Fin M) : Fin N → unitInterval :=
  fun j ↦ gp M (cen (a j)) (ks j)

/-- The law of a round with bits `a`. -/
def rho (M : ℕ) (a : Row N) : Round N →₀ ℝ :=
  ∑ ks : Fin N → Fin M, (1 / (M : ℝ) ^ N) • Finsupp.single (rep M a ks, 0) 1

/-- Resampling one coordinate of a uniformly distributed function. -/
theorem sum_update {ι κ E : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [AddCommMonoid E]
    (i : ι) (F : (ι → κ) → E) :
    ∑ f : ι → κ, ∑ k : κ, F (Function.update f i k) = Fintype.card κ • ∑ f : ι → κ, F f := by
  have h : ∑ p : (ι → κ) × κ, F (Function.update p.1 i p.2) = ∑ p : (ι → κ) × κ, F p.1 := by
    let e : (ι → κ) × κ → (ι → κ) × κ := fun p ↦ (Function.update p.1 i p.2, p.1 i)
    have he : Function.Involutive e := fun p ↦ by simp [e]
    exact Fintype.sum_equiv he.toPerm _ _ fun p ↦ rfl
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  rw [h]
  simp [Finset.smul_sum]

theorem rep_update (a : Row N) (ks : Fin N → Fin M) (i : Fin N) (k : Fin M) :
    rep M a (Function.update ks i k) = Function.update (rep M a ks) i (gp M (cen (a i)) k) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [rep]
  · simp [rep, hj]

/-- The report of `i` can be averaged first. -/
theorem rho_eq (hM : 0 < M) (a : Row N) (i : Fin N) :
    rho M a = ∑ ks : Fin N → Fin M, (1 / (M : ℝ) ^ N) •
      ∑ k ∈ Finset.range M, (1 / (M : ℝ)) •
        Finsupp.single (rd i (gp M (cen (a i)) k) (rep M a ks) 0) 1 := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have h := sum_update (κ := Fin M) i fun ks : Fin N → Fin M ↦
    (Finsupp.single ((rep M a ks, 0) : Round N) (1 : ℝ))
  have h1 : ∀ ks : Fin N → Fin M, ∑ k ∈ Finset.range M, (1 / (M : ℝ)) •
      Finsupp.single (rd i (gp M (cen (a i)) k) (rep M a ks) 0) (1 : ℝ) =
      (1 / (M : ℝ)) • ∑ k : Fin M,
        Finsupp.single ((rep M a (Function.update ks i k), 0) : Round N) (1 : ℝ) := by
    intro ks
    rw [Finset.sum_range, Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [rep_update]; rfl
  rw [rho, ← Finset.smul_sum]
  simp only [h1]
  rw [← Finset.smul_sum, ← Finset.smul_sum, h, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul (1 / (M : ℝ)), one_div_mul_cancel hM', one_smul]

theorem isProb_rho (hM : 0 < M) (a : Row N) : IsProb (rho M a) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  constructor
  · intro x
    rw [rho, sum_apply]
    refine Finset.sum_nonneg fun ks _ ↦ ?_
    rw [smul_apply, smul_eq_mul]
    exact mul_nonneg (by positivity) ((isProb_single _).nonneg x)
  · rw [rho, ← Finsupp.sum_finsetSum_index (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)]
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.sum_single_index]
    simp
    field_simp

/-- The error after `k` replaced rounds. -/
def ebd (M k : ℕ) : ℝ := (17 ^ k - 1) / (2 * M)

theorem ebd_succ (hM : 0 < M) (k : ℕ) : ebd M (k + 1) = 8 / M + 17 * ebd M k := by
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [ebd, ebd, pow_succ]; field_simp; ring

theorem ebd_nonneg (M k : ℕ) : 0 ≤ ebd M k :=
  div_nonneg (by linarith [one_le_pow₀ (show (1 : ℝ) ≤ 17 by norm_num) (n := k)]) (by positivity)

/-- The mixed difference in one round. -/
def nu (i : Fin N) (r r' : unitInterval) (z z' : Fin N → unitInterval) : Round N →₀ ℝ :=
  ∑ p : Bool × Bool, ((if p.1 then 1 else -1) * (if p.2 then 1 else -1) : ℝ) •
    Finsupp.single (rd i (if p.1 then r else r') (if p.2 then z else z') 0) 1

theorem map_update_dev (Φ : Wts (Round N) n) (μ : Fin n → Round N →₀ ℝ) (s : Fin n) (i : Fin N)
    (b r : unitInterval) (z : Fin 2 → Fin N → unitInterval) :
    Φ (Function.update μ s (dev i b r z)) =
      (1 - (b : ℝ)) * Φ (Function.update μ s (Finsupp.single (rd i r (z 0) 0) 1)) +
      b * Φ (Function.update μ s (Finsupp.single (rd i r (z 1) 1) 1)) := by
  rw [dev, MultilinearMap.map_update_add, MultilinearMap.map_update_smul,
    MultilinearMap.map_update_smul]
  rfl

theorem map_update_nu (Φ : Wts (Round N) n) (μ : Fin n → Round N →₀ ℝ) (s : Fin n) (i : Fin N)
    (r r' : unitInterval) (z z' : Fin N → unitInterval) :
    Φ (Function.update μ s (nu i r r' z z')) =
      ∑ p : Bool × Bool, ((if p.1 then 1 else -1) * (if p.2 then 1 else -1) : ℝ) *
        Φ (Function.update μ s
          (Finsupp.single (rd i (if p.1 then r else r') (if p.2 then z else z') 0) 1)) := by
  rw [nu, MultilinearMap.map_update_sum]
  exact Finset.sum_congr rfl fun p _ ↦ by rw [MultilinearMap.map_update_smul]; rfl

section
variable {A : Mechanism N T}

/-- The extension of the probability of `i` after `n` rounds. -/
abbrev Phi (A : Mechanism N T) (i : Fin N) (hn : n ≤ T) : Wts (Round N) n := ml n (A.p i hn)

theorem p_mem (A : Mechanism N T) (i : Fin N) (hn : n ≤ T) (h : History N n) :
    A.p i hn h ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : ∀ j, 0 ≤ A.p j hn h := fun j ↦ (A.choice hn h).nonneg j
  have h1 : ∑ j, A.p j hn h = 1 := by
    have := (A.choice hn h).total
    rwa [Finsupp.sum_fintype _ _ (by simp)] at this
  exact ⟨h0 i, h1 ▸ Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)⟩

theorem sum_p (A : Mechanism N T) (hn : n ≤ T) (h : History N n) : ∑ j, A.p j hn h = 1 := by
  have := (A.choice hn h).total
  rwa [Finsupp.sum_fintype _ _ (by simp)] at this

theorem isProb_update {μ : Fin n → Round N →₀ ℝ} {s : Fin n} (h : ∀ v ≠ s, IsProb (μ v))
    {ν : Round N →₀ ℝ} (hν : IsProb ν) (v : Fin n) : IsProb (Function.update μ s ν v) := by
  by_cases hv : v = s
  · subst hv; rwa [Function.update_self]
  · rw [Function.update_of_ne hv]; exact h v hv

/-- The rounds up to `s`, then `k` rounds with bits, then truthful rounds. -/
structure Mixed (M : ℕ) (i : Fin N) (s : Fin n) (k : ℕ) (μ : Fin n → Round N →₀ ℝ) : Prop where
  before : ∀ v < s, IsProb (μ v)
  bits : ∀ v > s, v.val < s.val + 1 + k → ∃ a, μ v = rho M a
  truthful : ∀ v : Fin n, s.val + 1 + k ≤ v.val → ∃ b z, μ v = dev i b b z

theorem Mixed.isProb (hM : 0 < M) {i : Fin N} {s : Fin n} {k : ℕ} {μ : Fin n → Round N →₀ ℝ}
    (h : Mixed M i s k μ) (v : Fin n) (hv : v ≠ s) : IsProb (μ v) := by
  rcases lt_or_gt_of_ne hv with h1 | h1
  · exact h.before v h1
  · by_cases h2 : v.val < s.val + 1 + k
    · obtain ⟨a, ha⟩ := h.bits v h1 h2
      rw [ha]; exact isProb_rho hM a
    · obtain ⟨b, z, hb⟩ := h.truthful v (by omega)
      rw [hb]; exact isProb_dev i b b z

/-- With truthful later rounds the mixed difference is zero. -/
theorem nu_zero (hA : A.OnlineICBI) (hM : 0 < M) (i : Fin N) (hn : n ≤ T) (s : Fin n)
    {μ : Fin n → Round N →₀ ℝ} (hμ : Mixed M i s 0 μ) {r r' : unitInterval}
    (hr : (r : ℝ) ≤ 7 / 8) (hr' : (r' : ℝ) ≤ 7 / 8) (z z' : Fin N → unitInterval) :
    Phi A i hn (Function.update μ s (nu i r r' z z')) = 0 := by
  let f : (Fin N → unitInterval) → Fin 2 → unitInterval → ℝ := fun z o r ↦
    Phi A i hn (Function.update μ s (Finsupp.single (rd i r z o) 1))
  have hf : ∀ z o r, f z o r ∈ Set.Icc (0 : ℝ) 1 := fun z o r ↦
    ml_mem (p_mem A i hn) fun v ↦ isProb_update (hμ.isProb hM) (isProb_single _) v
  have hprop : ∀ w : Fin N → unitInterval, Proper (f w 0) (f z 1) := by
    intro w b r
    have := weak_honesty hA i hn s μ (fun v hv ↦ (hμ.before v hv).nonneg)
      (fun v hv ↦ hμ.truthful v (by have := Fin.lt_def.1 hv; omega)) b r ![w, z]
    rw [map_update_dev, map_update_dev] at this
    exact this
  have h1 := (hprop z).sub_eq (hprop z') (hf z 1) hr hr'
  rw [map_update_nu, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  change 1 * 1 * f z 0 r + 1 * -1 * f z' 0 r + (-1 * 1 * f z 0 r' + -1 * -1 * f z' 0 r') = 0
  linarith

/-- The mixed difference stays small when later rounds are replaced by bits. -/
theorem abs_nu_le (hA : A.OnlineICBI) (hM : 0 < M) (i : Fin N) (hn : n ≤ T) (s : Fin n)
    {r r' : unitInterval} (hr : (r : ℝ) ≤ 7 / 8) (hr' : (r' : ℝ) ≤ 7 / 8)
    (z z' : Fin N → unitInterval) (k : ℕ) {μ : Fin n → Round N →₀ ℝ} (hμ : Mixed M i s k μ) :
    |Phi A i hn (Function.update μ s (nu i r r' z z'))| ≤ ebd M k := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  induction k generalizing μ with
  | zero => rw [nu_zero hA hM i hn s hμ hr hr']; simp [ebd]
  | succ k ih =>
    by_cases hw : s.val + 1 + k < n
    swap
    · refine (ih ⟨hμ.before, fun v hv h ↦ hμ.bits v hv (by omega), fun v hv ↦ ?_⟩).trans ?_
      · have := v.2; omega
      · rw [ebd_succ hM]
        have := ebd_nonneg M k
        have : (0 : ℝ) ≤ 8 / M := by positivity
        linarith
    let w : Fin n := ⟨s.val + 1 + k, hw⟩
    have hsw : s < w := Fin.lt_def.2 (by simp only [w]; omega)
    obtain ⟨a, ha⟩ := hμ.bits w hsw (by simp only [w]; omega)
    let sg : Bool × Bool → ℝ := fun p ↦ (if p.1 then 1 else -1) * (if p.2 then 1 else -1)
    let pt : Bool × Bool → Round N →₀ ℝ := fun p ↦
      Finsupp.single (rd i (if p.1 then r else r') (if p.2 then z else z') 0) 1
    -- replacing round `w`
    have hμw : ∀ ξ b y, ξ = dev i b b y → Mixed M i s k (Function.update μ w ξ) := by
      intro ξ b y hξ
      refine ⟨fun v hv ↦ ?_, fun v hv h ↦ ?_, fun v hv ↦ ?_⟩
      · rw [Function.update_of_ne (hv.trans hsw).ne]; exact hμ.before v hv
      · have hvw : v ≠ w := fun h' ↦ by rw [h'] at h; simp only [w] at h; omega
        rw [Function.update_of_ne hvw]; exact hμ.bits v hv (by omega)
      · by_cases hvw : v = w
        · subst hvw; exact ⟨b, y, by rw [Function.update_self, hξ]⟩
        · rw [Function.update_of_ne hvw]
          refine hμ.truthful v ?_
          have : v.val ≠ w.val := fun h ↦ hvw (Fin.ext h)
          simp only [w] at this; omega
    let L : (Round N →₀ ℝ) → ℝ := fun ξ ↦
      Phi A i hn (Function.update (Function.update μ s (nu i r r' z z')) w ξ)
    let Lp : Bool × Bool → (Round N →₀ ℝ) → ℝ := fun p ξ ↦
      Phi A i hn (Function.update (Function.update μ s (pt p)) w ξ)
    have hL : ∀ ξ, L ξ = ∑ p, sg p * Lp p ξ := by
      intro ξ
      simp only [L, Lp]
      rw [Function.update_comm hsw.ne, map_update_nu]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [Function.update_comm hsw.ne]
    have hgoal : Phi A i hn (Function.update μ s (nu i r r' z z')) = L (rho M a) := by
      simp only [L]
      rw [← ha, Function.update_comm hsw.ne, Function.update_eq_self]
    -- the bound for one vector of reports of the others
    have key : ∀ Z : Fin N → unitInterval,
        |∑ k' ∈ Finset.range M, (1 / (M : ℝ)) *
          L (Finsupp.single (rd i (gp M (cen (a i)) k') Z 0) 1)| ≤ ebd M (k + 1) := by
      intro Z
      let u : Bool × Bool → Fin 2 → unitInterval → ℝ := fun p o x ↦
        Lp p (Finsupp.single (rd i x Z o) 1)
      have hpr : ∀ p, ∀ v ≠ w, IsProb (Function.update μ s (pt p) v) := by
        intro p v hv
        refine isProb_update (fun v' hv' ↦ ?_) (isProb_single _) v
        exact hμ.isProb hM v' hv'
      have hu : ∀ p o x, u p o x ∈ Set.Icc (0 : ℝ) 1 := fun p o x ↦
        ml_mem (p_mem A i hn) fun v ↦ isProb_update (hpr p) (isProb_single _) v
      have hprop : ∀ p, Proper (u p 0) (u p 1) := by
        intro p b x
        have := weak_honesty hA i hn w (Function.update μ s (pt p))
          (fun v hv ↦ (hpr p v hv.ne).nonneg) (fun v hv ↦ by
            rw [Function.update_of_ne (hsw.trans hv).ne']
            refine hμ.truthful v ?_
            have := Fin.lt_def.1 hv
            simp only [w] at this; omega) b x fun _ ↦ Z
        rw [map_update_dev, map_update_dev] at this
        exact this
      have hcen := cen_mem (a i)
      have h1 : ∀ p, |∑ k' ∈ Finset.range M, u p 0 (gp M (cen (a i)) k') / M -
          lin M (cen (a i)) fun b ↦ (1 - (b : ℝ)) * u p 0 b + b * u p 1 b| ≤ 2 / M := fun p ↦
        (hprop p).grid hM hcen.1 (by linarith [hcen.2]) (hu p 0) (hu p 1)
      have h2 : |lin M (cen (a i)) fun b ↦
          ∑ p, sg p * ((1 - (b : ℝ)) * u p 0 b + b * u p 1 b)| ≤ 17 * ebd M k := by
        refine abs_lin_le hM hcen.1 (by linarith [hcen.2]) fun b ↦ ?_
        have h3 := ih (hμw _ b (fun _ ↦ Z) rfl)
        rw [← Function.update_comm hsw.ne] at h3
        have h4 := hL (dev i b b fun _ ↦ Z)
        simp only [L] at h4
        rw [h4] at h3
        simp only [Lp, map_update_dev] at h3
        exact h3
      rw [lin_sum] at h2
      have h3 : ∑ k' ∈ Finset.range M, (1 / (M : ℝ)) *
          L (Finsupp.single (rd i (gp M (cen (a i)) k') Z 0) 1) =
          ∑ p, sg p * ∑ k' ∈ Finset.range M, u p 0 (gp M (cen (a i)) k') / M := by
        simp only [hL, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun k' _ ↦ by
          simp only [u]; ring
      have h4 : |∑ p, sg p * (∑ k' ∈ Finset.range M, u p 0 (gp M (cen (a i)) k') / M -
          lin M (cen (a i)) fun b ↦ (1 - (b : ℝ)) * u p 0 b + b * u p 1 b)| ≤ 8 / M := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc _ ≤ ∑ _p : Bool × Bool, 2 / (M : ℝ) := Finset.sum_le_sum fun p _ ↦ by
              rw [abs_mul]
              have : |sg p| = 1 := by
                obtain ⟨p1, p2⟩ := p
                cases p1 <;> cases p2 <;> norm_num [sg]
              rw [this, one_mul]; exact h1 p
          _ = 8 / M := by simp; ring
      simp only [mul_sub, Finset.sum_sub_distrib] at h4
      rw [h3, ebd_succ hM]
      have h5 := abs_add_le (∑ p, sg p * ∑ k' ∈ Finset.range M, u p 0 (gp M (cen (a i)) k') / M -
        ∑ p, sg p * lin M (cen (a i)) fun b ↦ (1 - (b : ℝ)) * u p 0 b + b * u p 1 b)
        (∑ p, sg p * lin M (cen (a i)) fun b ↦ (1 - (b : ℝ)) * u p 0 b + b * u p 1 b)
      rw [sub_add_cancel] at h5
      linarith
    rw [hgoal]
    have h1 : L (rho M a) = ∑ ks : Fin N → Fin M, (1 / (M : ℝ) ^ N) *
        ∑ k' ∈ Finset.range M, (1 / (M : ℝ)) *
          L (Finsupp.single (rd i (gp M (cen (a i)) k') (rep M a ks) 0) 1) := by
      simp only [L]
      rw [rho_eq hM a i, MultilinearMap.map_update_sum]
      refine Finset.sum_congr rfl fun ks _ ↦ ?_
      rw [MultilinearMap.map_update_smul, MultilinearMap.map_update_sum]
      simp only [MultilinearMap.map_update_smul]
      rfl
    rw [h1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _ks : Fin N → Fin M, (1 / (M : ℝ) ^ N) * ebd M (k + 1) :=
          Finset.sum_le_sum fun ks _ ↦ by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (key _) (by positivity)
      _ = _ := by simp; field_simp

/-- The selection probabilities on binary histories. -/
def PM (A : Mechanism N T) (M : ℕ) (i : Fin N) (hn : n ≤ T) (b : Fin n → Row N) : ℝ :=
  Phi A i hn fun s ↦ rho M (b s)

theorem PM_mem (hM : 0 < M) (i : Fin N) (hn : n ≤ T) (b : Fin n → Row N) :
    PM A M i hn b ∈ Set.Icc (0 : ℝ) 1 :=
  ml_mem (p_mem A i hn) fun _ ↦ isProb_rho hM _

theorem sum_PM (hM : 0 < M) (hn : n ≤ T) (b : Fin n → Row N) : ∑ i, PM A M i hn b = 1 := by
  have h := ml_sum Finset.univ (fun _ ↦ 1) (fun i ↦ A.p i hn) fun s ↦ rho M (b s)
  simp only [one_mul, sum_p] at h
  exact h.symm.trans (ml_const_prob 1 fun _ ↦ isProb_rho hM _)

/-- The change of the probability of `i` when its bit in round `s` changes. -/
def dif (P : (Fin n → Row N) → ℝ) (i : Fin N) (b : Fin n → Row N) (s : Fin n) (a : Row N) : ℝ :=
  P (Function.update b s (Function.update a i true)) -
    P (Function.update b s (Function.update a i false))

theorem abs_dif_sub_le (hA : A.OnlineICBI) (hM : 0 < M) (i : Fin N) (hn : n ≤ T)
    (b : Fin n → Row N) (s : Fin n) (a a' : Row N) :
    |dif (PM A M i hn) i b s a - dif (PM A M i hn) i b s a'| ≤ ebd M n := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hu : ∀ c, PM A M i hn (Function.update b s c) =
      Phi A i hn (Function.update (fun v ↦ rho M (b v)) s (rho M c)) := by
    intro c
    refine congrArg (fun μ ↦ Phi A i hn μ) (funext fun v ↦ ?_)
    by_cases hv : v = s
    · subst hv; simp
    · simp [hv]
  have hrep : ∀ (a : Row N) (c : Bool) (ks : Fin N → Fin M) (r : unitInterval),
      rd i r (rep M (Function.update a i c) ks) 0 = rd i r (rep M a ks) 0 := by
    intro a c ks r
    refine Prod.ext (funext fun j ↦ ?_) rfl
    by_cases hj : j = i
    · subst hj; simp [rd]
    · simp [rd, rep, hj]
  have hmix : Mixed M i s n fun v ↦ rho M (b v) :=
    ⟨fun v _ ↦ isProb_rho hM _, fun v _ _ ↦ ⟨_, rfl⟩, fun v hv ↦ by have := v.2; omega⟩
  have h1 : dif (PM A M i hn) i b s a - dif (PM A M i hn) i b s a' =
      ∑ ks : Fin N → Fin M, (1 / (M : ℝ) ^ N) * ∑ k ∈ Finset.range M, (1 / (M : ℝ)) *
        Phi A i hn (Function.update (fun v ↦ rho M (b v)) s
          (nu i (gp M (cen true) k) (gp M (cen false) k) (rep M a ks) (rep M a' ks))) := by
    simp only [dif, hu]
    rw [← MultilinearMap.map_update_sub, ← MultilinearMap.map_update_sub,
      ← MultilinearMap.map_update_sub]
    simp only [rho_eq hM _ i, Function.update_self, hrep]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      MultilinearMap.map_update_sum]
    refine Finset.sum_congr rfl fun ks _ ↦ ?_
    rw [← smul_sub, ← smul_sub, ← smul_sub, MultilinearMap.map_update_smul,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      MultilinearMap.map_update_sum]
    simp only [RingHom.id_apply, smul_eq_mul]
    refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [← smul_sub, ← smul_sub, ← smul_sub, MultilinearMap.map_update_smul]
    simp only [RingHom.id_apply, smul_eq_mul]
    refine congrArg _ (congrArg _ (congrArg _ ?_))
    rw [nu, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
    module
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _ks : Fin N → Fin M, (1 / (M : ℝ) ^ N) * ebd M n :=
        Finset.sum_le_sum fun ks _ ↦ by
          rw [abs_mul, abs_of_nonneg (by positivity)]
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
            (by positivity)
          calc _ ≤ ∑ _k ∈ Finset.range M, (1 / (M : ℝ)) * ebd M n :=
                Finset.sum_le_sum fun k hk ↦ by
                  have hk' := (Finset.mem_range.1 hk).le
                  rw [abs_mul, abs_of_nonneg (by positivity)]
                  exact mul_le_mul_of_nonneg_left (abs_nu_le hA hM i hn s
                    (gp_le hM (cen_mem _).1 (cen_mem _).2 hk')
                    (gp_le hM (cen_mem _).1 (cen_mem _).2 hk') _ _ n hmix) (by positivity)
            _ = ebd M n := by simp; field_simp
    _ = _ := by simp; field_simp

end

end HonestForecasters
