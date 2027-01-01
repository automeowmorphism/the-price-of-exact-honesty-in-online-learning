module

public import Honest.Noise

/-!
# Walks on estimated losses, over all rounds
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N T : ℕ}

/-- The probabilities of the five cases of the estimate `est i a x`. -/
def ewt (i a : Fin N) (x : Fin N → ℝ) : Fin 5 → ℝ :=
  ![(1 - x i) / 3, x i / 3, (1 - x a) / 3, x a / 3, 1 / 3]

/-- The values of the estimate in the five cases. -/
def vl (i a : Fin N) (x : Fin N → ℝ) : Fin 5 → Fin N → ℝ :=
  ![0, bv i 3, 0, bv a 3, (3 : ℝ) • rest i a x]

section
variable {i a : Fin N} {x : Fin N → ℝ} (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1)
include hx

theorem ewt_nonneg (c : Fin 5) : 0 ≤ ewt i a x c := by
  have h1 := hx i
  have h2 := hx a
  fin_cases c <;> simp [ewt] <;> linarith [h1.1, h1.2, h2.1, h2.2]

omit hx in
theorem sum_ewt : ∑ c, ewt i a x c = 1 := by simp [ewt, Fin.sum_univ_succ]; ring

theorem vl_mem (c : Fin 5) (j : Fin N) : vl i a x c j ∈ Set.Icc (0 : ℝ) 3 := by
  have h := hx j
  have hs : ∀ u : Fin N, (bv u 3 : Fin N → ℝ) j ∈ Set.Icc (0 : ℝ) 3 := by
    intro u
    by_cases hu : j = u
    · subst hu; simp
    · simp [Pi.single_eq_of_ne hu]
  fin_cases c
  · simp [vl]
  · exact hs i
  · simp [vl]
  · exact hs a
  · by_cases hj : j = i ∨ j = a
    · simp [vl, rest_of_eq hj]
    · simp only [vl, Fin.reduceFinMk, Matrix.cons_val, Pi.smul_apply, rest_of_ne hj, smul_eq_mul]
      constructor <;> linarith [h.1, h.2]

omit hx in
theorem vl_mean (hia : i ≠ a) (j : Fin N) : ∑ c, ewt i a x c * vl i a x c j = x j := by
  simp only [Fin.sum_univ_succ, ewt, vl]
  by_cases h1 : j = i
  · subst h1; simp [Pi.single_eq_of_ne hia, rest_of_eq (Or.inl rfl)]
  · by_cases h2 : j = a
    · subst h2; simp [Pi.single_eq_of_ne h1, rest_of_eq (Or.inr rfl)]
    · simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, rest_of_ne (not_or.2 ⟨h1, h2⟩)]

omit hx in
theorem est_eq (i a : Fin N) (x : Fin N → ℝ) : est i a x = ∑ c, sh (vl i a x c) (ewt i a x c) := by
  simp only [est, Fin.sum_univ_succ, ewt, vl]
  simp
  abel

end

/-- The estimated losses for the choices `ω`. -/
def smp (i a : Fin N) (x : ℕ → Fin N → ℝ) (ω : Fin T → Fin 5) (s : ℕ) : Fin N → ℝ :=
  if h : s < T then vl i a (x s) (ω ⟨s, h⟩) else 0

/-- The expectation over the estimates of `T` rounds of a function of the estimated losses. -/
def Ev (T : ℕ) (i a : Fin N) (x : ℕ → Fin N → ℝ) (φ : (ℕ → Fin N → ℝ) → ℝ) : ℝ :=
  pE (fun s : Fin T ↦ ewt i a (x s)) fun ω ↦ φ (smp i a x ω)

variable {i a : Fin N} {x : ℕ → Fin N → ℝ}

theorem smp_update (ω : Fin T → Fin 5) (s : Fin T) (c : Fin 5) :
    smp i a x (Function.update ω s c) = Function.update (smp i a x ω) s (vl i a (x s) c) := by
  funext r
  by_cases hr : r = s
  · subst hr; simp [smp]
  · rw [Function.update_of_ne hr]
    simp only [smp]
    split_ifs with h
    · rw [Function.update_of_ne (fun h' ↦ hr (by rw [← h']))]
    · rfl

theorem smp_mem (hx : ∀ s j, x s j ∈ Set.Icc (0 : ℝ) 1) (ω : Fin T → Fin 5) (s : ℕ) (j : Fin N) :
    smp i a x ω s j ∈ Set.Icc (0 : ℝ) 3 := by
  simp only [smp]
  split_ifs with h
  · exact vl_mem (hx s) _ _
  · simp

section
variable {φ ψ : (ℕ → Fin N → ℝ) → ℝ}

theorem Ev_mono (hx : ∀ s j, x s j ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ y : ℕ → Fin N → ℝ, (∀ s j, y s j ∈ Set.Icc (0 : ℝ) 3) → φ y ≤ ψ y) :
    Ev T i a x φ ≤ Ev T i a x ψ := by
  unfold Ev
  exact pE_mono (p := fun s : Fin T ↦ ewt i a (x s)) (fun s c ↦ ewt_nonneg (hx s) c)
    fun ω ↦ h _ (smp_mem hx ω)

theorem Ev_const (c : ℝ) : Ev T i a x (fun _ ↦ c) = c := pE_const (fun _ ↦ sum_ewt) c

theorem Ev_add : Ev T i a x (fun y ↦ φ y + ψ y) = Ev T i a x φ + Ev T i a x ψ := pE_add _ _

theorem Ev_mul (c : ℝ) : Ev T i a x (fun y ↦ c * φ y) = c * Ev T i a x φ := pE_mul c _

theorem Ev_sub : Ev T i a x (fun y ↦ φ y - ψ y) = Ev T i a x φ - Ev T i a x ψ := by
  have := Ev_add (T := T) (i := i) (a := a) (x := x) (φ := φ) (ψ := fun y ↦ (-1) * ψ y)
  rw [Ev_mul] at this
  rw [show (fun y ↦ φ y - ψ y) = fun y ↦ φ y + (-1) * ψ y by funext y; ring, this]; ring

theorem Ev_sum {α : Type*} (A : Finset α) (φ : α → (ℕ → Fin N → ℝ) → ℝ) :
    Ev T i a x (fun y ↦ ∑ u ∈ A, φ u y) = ∑ u ∈ A, Ev T i a x (φ u) := pE_sum _ _

theorem Ev_nonneg (hx : ∀ s j, x s j ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ y : ℕ → Fin N → ℝ, (∀ s j, y s j ∈ Set.Icc (0 : ℝ) 3) → 0 ≤ φ y) :
    0 ≤ Ev T i a x φ := by
  rw [← Ev_const (T := T) (i := i) (a := a) (x := x) 0]; exact Ev_mono hx h

/-- The estimate of one round may be averaged first. -/
theorem Ev_resample {n : ℕ} (hn : n < T) (φ : (ℕ → Fin N → ℝ) → ℝ) : Ev T i a x φ =
    Ev T i a x fun y ↦ ∑ c, ewt i a (x n) c * φ (Function.update y n (vl i a (x n) c)) := by
  unfold Ev
  rw [pE_resample (s := (⟨n, hn⟩ : Fin T)) sum_ewt]
  simp only [smp_update]

/-- The function depends on the first `n` rounds only. -/
def Past (n : ℕ) (φ : (ℕ → Fin N → ℝ) → ℝ) : Prop :=
  ∀ ⦃y y' : ℕ → Fin N → ℝ⦄, (∀ m < n, y m = y' m) → φ y = φ y'

theorem Past.update {n : ℕ} (h : Past n φ) (y : ℕ → Fin N → ℝ) (v : Fin N → ℝ) :
    φ (Function.update y n v) = φ y := h fun _ hm ↦ Function.update_of_ne hm.ne _ _

end

/-! ## The two walks -/

/-- The projected parts of the walk on the losses and of the walk on the estimates. The numbers
`α` and `β` come from the comparison of the two projections. -/
theorem cut_compare (hia : i ≠ a) (hx : ∀ s j, x s j ∈ Set.Icc (0 : ℝ) 1) (ξ : Fin N → ℝ)
    (m h : Fin N) {R R' L α β : ℝ} (hR : 0 < R) (hR' : 0 < R') (hL : R ≤ L) (hL' : R' ≤ L)
    (hc : ∀ u w : ℂ, ‖clamp R u - clamp R' w‖ ^ 2 ≤
      ‖u - w‖ ^ 2 + α * ‖u - clamp R u‖ + β * ‖w - clamp R' w‖)
    (v : (ℕ → Fin N → ℝ) → ℕ → ℝ) (hv : ∀ y n, v y n ∈ Set.Icc (0 : ℝ) 1)
    (hvp : ∀ n, Past n fun y ↦ v y n) :
    -(α * ∑ n ∈ Finset.range T, Ev T i a x (fun y ↦ v y n) * cut R ξ m h x n) -
        β * ∑ n ∈ Finset.range T, Ev T i a x (fun y ↦ v y n * cut R' ξ m h y n) ≤
      4 * L ^ 2 * (1 + Ev T i a x fun y ↦ ∑ n ∈ Finset.range T, |v y (n + 1) - v y n|) +
        T * (100 * (1 + L * ∑ h, |ξ h|) ^ 2) := by
  have hL0 : 0 < L := hR.trans_le hL
  set κ := 100 * (1 + L * ∑ h, |ξ h|) ^ 2 with hκ
  let Δ : (ℕ → Fin N → ℝ) → ℕ → ℝ := fun y n ↦ ‖walk R ξ m h x n - walk R' ξ m h y n‖ ^ 2
  have hd : ∀ y n, ‖walk R ξ m h x n - walk R' ξ m h y n‖ ≤ 2 * L := fun y n ↦ by
    refine (norm_sub_le _ _).trans ?_
    linarith [norm_walk_le ξ m h x n hR, norm_walk_le ξ m h y n hR']
  -- one round
  have step : ∀ n < T, Ev T i a x (fun y ↦ v y n * (Δ y (n + 1) - β * cut R' ξ m h y n)) ≤
      Ev T i a x (fun y ↦ v y n * (Δ y n + α * cut R ξ m h x n + κ)) := by
    intro n hn
    rw [Ev_resample hn]
    refine Ev_mono hx fun y _ ↦ ?_
    simp only [(hvp n).update y]
    have e : ∑ c, ewt i a (x n) c * (v y n * (Δ (Function.update y n (vl i a (x n) c)) (n + 1) -
        β * cut R' ξ m h (Function.update y n (vl i a (x n) c)) n)) =
        v y n * ∑ c, ewt i a (x n) c * (Δ (Function.update y n (vl i a (x n) c)) (n + 1) -
          β * cut R' ξ m h (Function.update y n (vl i a (x n) c)) n) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (hv y n).1
    set r := walk R ξ m h x n
    set s := walk R' ξ m h y n
    have hw : ∀ u, walk R' ξ m h (Function.update y n u) n = s := fun u ↦
      walk_congr _ _ _ _ _ fun k hk ↦ Function.update_of_ne hk.ne _ _
    have h1 := noise_step (fun c ↦ ewt_nonneg (hx n) c) sum_ewt (fun c j ↦ vl_mem (hx n) c j)
      (hx n) (vl_mean hia) ξ m h ((norm_walk_le ξ m h y n hR').trans hL') (hd y n)
    have h2 : ∀ c, Δ (Function.update y n (vl i a (x n) c)) (n + 1) -
        β * cut R' ξ m h (Function.update y n (vl i a (x n) c)) n ≤
        ‖(r + ((x n m - x n h : ℝ) : ℂ)) - rot ξ (vl i a (x n) c - x n) *
          (s + ((vl i a (x n) c m - vl i a (x n) c h : ℝ) : ℂ))‖ ^ 2 +
          α * cut R ξ m h x n := by
      intro c
      set Y := vl i a (x n) c
      set w := s + ((Y m - Y h : ℝ) : ℂ) with hwdef
      set u := r + ((x n m - x n h : ℝ) : ℂ) with hudef
      have h3 := hc u (rot ξ (Y - x n) * w)
      have e1 : Δ (Function.update y n Y) (n + 1) =
          ‖clamp R u - clamp R' (rot ξ (Y - x n) * w)‖ ^ 2 := by
        simp only [Δ]
        rw [walk, walk, hw, Function.update_self, clamp_rot,
          show rot ξ Y = rot ξ (x n) * rot ξ (Y - x n) by rw [← rot_add]; congr 1; abel,
          mul_assoc, ← mul_sub, norm_mul, norm_rot, one_mul]
      have e2 : cut R' ξ m h (Function.update y n Y) n =
          ‖rot ξ (Y - x n) * w - clamp R' (rot ξ (Y - x n) * w)‖ := by
        rw [cut, hw, Function.update_self, clamp_rot, ← mul_sub, norm_mul, norm_rot, one_mul]
      have e3 : cut R ξ m h x n = ‖u - clamp R u‖ := rfl
      rw [e1, e2, e3]
      linarith
    have h3 := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (h2 c) (ewt_nonneg (i := i) (a := a) (hx n) c)
    have e4 : ∀ (f : Fin 5 → ℝ) (b : ℝ), ∑ c, ewt i a (x n) c * (f c + b) =
        ∑ c, ewt i a (x n) c * f c + b := fun f b ↦ by
      simp only [mul_add, Finset.sum_add_distrib]
      rw [← Finset.sum_mul, sum_ewt, one_mul]
    rw [e4] at h3
    have e5 : Δ y n = ‖r - s‖ ^ 2 := rfl
    rw [e5]
    linarith
  -- all rounds
  have h1 : Ev T i a x (fun y ↦ ∑ n ∈ Finset.range T, v y n * -(Δ y (n + 1) - Δ y n)) ≤
      Ev T i a x fun y ↦ 4 * L ^ 2 * (1 + ∑ n ∈ Finset.range T, |v y (n + 1) - v y n|) := by
    refine Ev_mono hx fun y _ ↦ ?_
    refine (sum_mul_sub_le (v y) (Δ y) (4 * L ^ 2) (fun n ↦ (hv y n).1)
      (fun n ↦ ⟨by positivity, ?_⟩) T).trans ?_
    · have := pow_le_pow_left₀ (norm_nonneg _) (hd y n) 2
      simp only [Δ]; linarith
    · exact mul_le_mul_of_nonneg_left (by linarith [(hv y 0).2]) (by positivity)
  rw [Ev_mul, Ev_add, Ev_const, Ev_sum] at h1
  have h2 : ∀ n ∈ Finset.range T, -(α * (Ev T i a x (fun y ↦ v y n) * cut R ξ m h x n)) -
      β * Ev T i a x (fun y ↦ v y n * cut R' ξ m h y n) ≤
      Ev T i a x (fun y ↦ v y n * -(Δ y (n + 1) - Δ y n)) + κ := by
    intro n hn
    have h3 := step n (Finset.mem_range.1 hn)
    have e1 : Ev T i a x (fun y ↦ v y n * (Δ y (n + 1) - β * cut R' ξ m h y n)) =
        Ev T i a x (fun y ↦ v y n * Δ y (n + 1)) -
          β * Ev T i a x (fun y ↦ v y n * cut R' ξ m h y n) := by
      rw [← Ev_mul, ← Ev_sub]; congr 1; funext y; ring
    have e2 : Ev T i a x (fun y ↦ v y n * (Δ y n + α * cut R ξ m h x n + κ)) =
        Ev T i a x (fun y ↦ v y n * Δ y n) +
          (α * cut R ξ m h x n + κ) * Ev T i a x (fun y ↦ v y n) := by
      rw [← Ev_mul, ← Ev_add]; congr 1; funext y; ring
    have e3 : Ev T i a x (fun y ↦ v y n * -(Δ y (n + 1) - Δ y n)) =
        Ev T i a x (fun y ↦ v y n * Δ y n) - Ev T i a x (fun y ↦ v y n * Δ y (n + 1)) := by
      rw [← Ev_sub]; congr 1; funext y; ring
    have h4 : Ev T i a x (fun y ↦ v y n) ≤ 1 := by
      rw [← Ev_const (T := T) (i := i) (a := a) (x := x) 1]
      exact Ev_mono hx fun y _ ↦ (hv y n).2
    have h5 : 0 ≤ κ := by positivity
    have h6 := mul_le_mul_of_nonneg_left h4 h5
    rw [e1, e2] at h3
    rw [e3]
    linarith
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  linarith

end HonestForecasters
