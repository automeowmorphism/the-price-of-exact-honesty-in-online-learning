module

public import Honest.Split
public import Honest.Transfer
public import Honest.UpperBound

/-!
# The extra transfer between two experts

For one pair of experts and one rate, the predictions for finitely many frequencies are added. The
transfer keeps the rule honest and its gain controls the error of the base rule.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N : ℕ} {θ r σ δ : ℝ} {T k : ℕ} {i j : Fin N}

/-! ## Measurability -/

theorem measurable_cum (n : ℕ) (m : Fin N) :
    Measurable fun y : ℕ → Fin N → ℝ ↦ cum y n m := by
  simp only [cum, Finset.sum_apply]; fun_prop

theorem measurable_walk (R : ℝ) (ξ : Fin N → ℝ) (i j : Fin N) (n : ℕ) :
    Measurable fun y : ℕ → Fin N → ℝ ↦ walk R ξ i j y n := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    simp only [walk, rot, clamp]
    have h1 : Measurable fun y : ℕ → Fin N → ℝ ↦
        walk R ξ i j y n + ((y n i - y n j : ℝ) : ℂ) :=
      ih.add (Complex.measurable_ofReal.comp (by fun_prop))
    refine Measurable.mul (by fun_prop) (Measurable.smul ?_ h1)
    exact Complex.measurable_ofReal.comp (measurable_const.min (measurable_const.div h1.norm))

theorem measurable_onPath (r θ : ℝ) (ξ : Fin N → ℝ) (i j : Fin N) (n : ℕ) :
    Measurable (onPath r θ ξ i j n) := by
  have h1 : ∀ m h, Measurable fun y : ℕ → Fin N → ℝ ↦ fol (16 * r) m h y n := fun m h ↦
    ((measurable_cum n m).sub (measurable_cum n h)).sub
      (Complex.measurable_re.comp (measurable_walk _ 0 m h n))
  have h2 : ∀ m, Measurable fun y : ℕ → Fin N → ℝ ↦ fw (16 * r) θ m y n := fun m ↦
    (Finset.measurable_sum _ fun h _ ↦
      Real.measurable_exp.comp ((h1 m h).const_mul θ)).inv
  exact ((h2 i).mul (h2 j)).mul
    ((Complex.measurable_re.comp (measurable_walk r ξ i j n)).div_const r)

theorem measurable_Ev {Ω : Type*} [MeasurableSpace Ω] {x : Ω → ℕ → Fin N → ℝ} (hx : Measurable x)
    {φ : (ℕ → Fin N → ℝ) → ℝ} (hφ : Measurable φ) :
    Measurable fun ω ↦ Ev T i j (x ω) φ := by
  have h1 : ∀ s m, Measurable fun ω ↦ x ω s m := fun s m ↦
    (measurable_pi_apply m).comp ((measurable_pi_apply s).comp hx)
  have h2 : ∀ s c, Measurable fun ω ↦ ewt i j (x ω s) c := by
    intro s c
    have a := h1 s i
    have b := h1 s j
    fin_cases c <;> simp [ewt] <;> fun_prop
  have h3 : ∀ s c, Measurable fun ω ↦ vl i j (x ω s) c := by
    intro s c
    refine measurable_pi_iff.2 fun m ↦ ?_
    fin_cases c
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · exact measurable_const
    · by_cases hm : m = i ∨ m = j
      · simp [vl, rest_of_eq hm]
      · simp only [vl, Fin.reduceFinMk, Matrix.cons_val, Pi.smul_apply, rest_of_ne hm]
        exact (h1 s m).const_smul (3 : ℝ)
  refine Finset.measurable_sum _ fun ω' _ ↦ Measurable.mul
    (Finset.measurable_prod _ fun s _ ↦ h2 _ _) (hφ.comp (measurable_pi_iff.2 fun s ↦ ?_))
  simp only [smp]
  split_ifs with h
  · exact h3 _ _
  · exact measurable_const

theorem measurable_ext' {n : ℕ} : Measurable fun x : Losses N n ↦ ext x :=
  measurable_pi_iff.2 fun s ↦ measurable_ext s

/-! ## Dependence on the past -/

theorem onPath_past (r θ : ℝ) (ξ : Fin N → ℝ) (i j : Fin N) (n : ℕ) {y y' : ℕ → Fin N → ℝ}
    (hy : ∀ s < n, y s = y' s) : onPath r θ ξ i j n y = onPath r θ ξ i j n y' := by
  have h1 := fv_past (R := 16 * r) (θ := θ) i j n hy
  have h2 := walk_congr r ξ i j n hy
  simp only at h1
  rw [onPath, onPath, h1, h2]

/-- A function of the first `n` rounds sees the losses of these rounds only. -/
theorem Ev_past {φ : (ℕ → Fin N → ℝ) → ℝ} {n : ℕ} (hn : n ≤ T)
    (hφ : ∀ y y' : ℕ → Fin N → ℝ, (∀ s < n, y s = y' s) → φ y = φ y') {x x' : ℕ → Fin N → ℝ}
    (hx : ∀ s < n, x s = x' s) : Ev T i j x φ = Ev T i j x' φ := by
  let z : ℕ → ℕ → Fin N → ℝ := fun m s ↦ if s < m then x s else x' s
  have h1 : ∀ m, n ≤ m → m ≤ T → Ev T i j (z m) φ = Ev T i j x' φ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      congr 1
      funext s
      simp only [z]
      split_ifs with h
      exacts [hx s h, rfl]
    | succ m hm ih =>
      intro hmT
      rw [← ih (by omega)]
      refine Ev_free (s := m) (by omega) (fun s hs ↦ ?_) fun y v ↦ hφ _ _ fun s hs ↦
        Function.update_of_ne (by omega) _ _
      simp only [z]
      have : s < m + 1 ↔ s < m := by omega
      simp only [this]
  rw [← h1 T hn le_rfl]
  have h2 : ∀ s : Fin T, z T s = x s := fun s ↦ ite_eq_left s.2
  have h3 : ∀ ω : Fin T → Fin 5, smp i j (z T) ω = smp i j x ω := fun ω ↦ by
    funext s
    simp only [smp]
    split_ifs with h
    · rw [h2 ⟨s, h⟩]
    · rfl
  simp only [Ev, h2, h3]

/-! ## The transfer -/

/-- A transfer from `i` to `j` that keeps the rule honest and pays for the error of the base rule
at the rate `θ`. The number `S` measures the moves of its walks. -/
structure Xfer (T k : ℕ) (r θ σ δ : ℝ) (i j : Fin N) where
  W : ℕ → (ℕ → Fin N → ℝ) → ℝ
  V : ℕ → ℕ → Fin N → (ℕ → Fin N → ℝ) → ℝ
  S : (ℕ → Fin N → ℝ) → ℝ
  meas : ∀ n, Measurable fun x : Losses N n ↦ W n (ext x)
  past : ∀ n ≤ T, ∀ x x' : ℕ → Fin N → ℝ, (∀ s < n, x s = x' s) → W n x = W n x'
  bound : ∀ n ≤ T, ∀ x : ℕ → Fin N → ℝ, (∀ s m, x s m ∈ Set.Icc (0 : ℝ) 1) →
    |W n x| ≤ 15 * om θ i j (cum x n)
  upd : ∀ n ≤ T, ∀ s < n, ∀ u, (u = i ∨ u = j) → ∀ (x : ℕ → Fin N → ℝ) (y : ℝ),
    W n (Function.update x s (Function.update (x s) u y)) = W n x + (y - x s u) * V n s u x
  congr : ∀ n, ∀ s < T, ∀ u, ∀ x x' : ℕ → Fin N → ℝ, (∀ v, v ≠ s → x' v = x v) →
    V n s u x' = V n s u x
  slope : ∀ n ≤ T, ∀ s < n, ∀ u, ∀ x : ℕ → Fin N → ℝ, (∀ s m, x s m ∈ Set.Icc (0 : ℝ) 1) →
    |V n s u x| ≤ 20 / r * om θ i j (cum (Function.update x s 0) n)
  gain : ∀ x : ℕ → Fin N → ℝ, (∀ s m, x s m ∈ Set.Icc (0 : ℝ) 1) →
    1 / 9 * S x - 25000 * (θ * r) * pathK T r θ x - 1500 * (r + T / r) ≤
      ∑ n ∈ Finset.range T, W n x * (x n i - x n j)
  le : ∀ x : ℕ → Fin N → ℝ, (∀ s m, x s m ∈ Set.Icc (0 : ℝ) 1) → pathA T r θ 0 i j x ≤ S x
  err : ∀ x : ℕ → Fin N → ℝ, (∀ s m, x s m ∈ Set.Icc (0 : ℝ) 1) →
    |∑ n ∈ Finset.range T, efld θ k i j x n (cum x n) * (x n i - x n j)| ≤
      T * δ + eps N k σ * (3 * S x + 64 * r + 48 * pathK T r θ x)

theorem exists_xfer [NeZero N] (hp : PathSmall N T r θ) (h : Tiny θ (16 * θ) T (k + 1) σ)
    (hs : 320 * (θ * r) * N * sineC ≤ 1 / 2) (hδ : 0 < δ) (hij : i ≠ j) :
    Nonempty (Xfer T k r θ σ δ i j) := by
  obtain ⟨Z₀, _, ξ₀, μ₀, hμ₀, hsum₀, herr₀⟩ := exists_waves hp h hij hs hδ
  have hr := hp.rad
  have hθ := hp.theta
  -- add the frequency zero
  let ξ : Option Z₀ → Fin N → ℝ := fun z ↦ z.elim 0 ξ₀
  let μ : Option Z₀ → ℝ := fun z ↦ z.elim 1 μ₀
  have hμ : ∀ z, 0 ≤ μ z := by
    rintro (_ | z)
    exacts [zero_le_one, hμ₀ z]
  let u : Option Z₀ → ℝ := fun z ↦ r * ∑ a, |ξ z a|
  have hu : ∀ z, 0 ≤ u z := fun z ↦
    mul_nonneg hr.le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hsum : ∑ z, μ z * (1 + u z) ^ 2 ≤ 5 := by
    rw [Fintype.sum_option]
    simp only [μ, u, ξ, Option.elim]
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero, mul_zero, add_zero, one_pow, mul_one]
    linarith
  have hsum1 : ∑ z, μ z * (1 + u z) ≤ 5 := by
    refine (Finset.sum_le_sum fun z _ ↦ ?_).trans hsum
    refine mul_le_mul_of_nonneg_left ?_ (hμ z)
    nlinarith [hu z, sq_nonneg (u z)]
  have hsum0 : ∑ z, μ z ≤ 5 := by
    refine (Finset.sum_le_sum fun z _ ↦ ?_).trans hsum1
    exact le_mul_of_one_le_right (hμ z) (by linarith [hu z])
  have hom : ∀ z : Fin N → ℝ, 0 ≤ om θ i j z := fun z ↦ (mq_pos _ z).le
  refine ⟨{
    W := fun n x ↦ ∑ z, μ z * pred T r θ (ξ z) i j x n
    V := fun n s v x ↦ ∑ z, μ z * evSlope T i j x (onPath r θ (ξ z) i j n) s v
    S := fun x ↦ ∑ z, μ z * pathA T r θ (ξ z) i j x
    meas := fun n ↦ ?_, past := ?_, bound := ?_, upd := ?_, congr := ?_, slope := ?_, gain := ?_
    le := ?_, err := ?_ }⟩
  · exact Finset.measurable_sum _ fun z _ ↦
      (measurable_Ev measurable_ext' (measurable_onPath r θ (ξ z) i j n)).const_mul _
  · intro n hn x x' hx
    refine Finset.sum_congr rfl fun z _ ↦ congrArg (fun S ↦ μ z * S) ?_
    exact Ev_past hn (fun y y' hy ↦ onPath_past r θ (ξ z) i j n hy) hx
  · intro n hn x hx
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ z ∈ Finset.univ, |μ z * pred T r θ (ξ z) i j x n| ≤
        μ z * (3 * om θ i j (cum x n)) := fun z _ ↦ by
      rw [abs_mul, abs_of_nonneg (hμ z), om_eq]
      exact mul_le_mul_of_nonneg_left (abs_pred_le hp hij hx (ξ z) hn) (hμ z)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_mul]
    have := mul_le_mul_of_nonneg_right hsum0 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (hom (cum x n)))
    linarith
  · intro n hn s hs' v hv x y
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have h1 := Ev_change (T := T) (x := x) hij (hs'.trans_le hn) hv y (onPath r θ (ξ z) i j n)
    change μ z * Ev T i j _ (onPath r θ (ξ z) i j n) =
      μ z * Ev T i j x (onPath r θ (ξ z) i j n) + _
    rw [h1]; ring
  · intro n s hs' v x x' hx
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [evSlope_congr hs' hx]
  · intro n hn s hs' v x hx
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    set o := om θ i j (cum (Function.update x s 0) n) with ho
    have h1 : ∀ z ∈ Finset.univ, |μ z * evSlope T i j x (onPath r θ (ξ z) i j n) s v| ≤
        μ z * (1 + u z) * (4 / r * o) := fun z _ ↦ by
      rw [abs_mul, abs_of_nonneg (hμ z), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hμ z)
      refine (abs_pred_slope_le hp hij hx (ξ z) hs' hn v).trans (le_of_eq ?_)
      rw [ho, om_eq]; ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_mul]
    have h2 : 0 ≤ 4 / r * o := mul_nonneg (by positivity) (hom _)
    refine (mul_le_mul_of_nonneg_right hsum1 h2).trans (le_of_eq ?_)
    ring
  · intro x hx
    have hPK : 0 ≤ pathK T r θ x :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pathA_nonneg _ _ _
    have h1 : ∀ z ∈ Finset.univ, 1 / 9 * (μ z * pathA T r θ (ξ z) i j x) -
        μ z * (5000 * (θ * r) * pathK T r θ x) - μ z * (1 + u z) ^ 2 * (300 * (r + T / r)) ≤
          μ z * ∑ n ∈ Finset.range T, pred T r θ (ξ z) i j x n * (x n i - x n j) := fun z _ ↦ by
      have := mul_le_mul_of_nonneg_left (pred_gain hp hx hij (ξ z)) (hμ z)
      refine le_trans (le_of_eq ?_) this
      ring
    have h2 := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.sum_mul] at h2
    have e : ∑ n ∈ Finset.range T, (∑ z, μ z * pred T r θ (ξ z) i j x n) * (x n i - x n j) =
        ∑ z, μ z * ∑ n ∈ Finset.range T, pred T r θ (ξ z) i j x n * (x n i - x n j) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [e]
    have h3 := mul_le_mul_of_nonneg_right hsum0
      (show 0 ≤ 5000 * (θ * r) * pathK T r θ x by positivity)
    have h4 := mul_le_mul_of_nonneg_right hsum (show 0 ≤ 300 * (r + T / r) by positivity)
    linarith
  · intro x hx
    rw [Fintype.sum_option]
    simp only [μ, ξ, Option.elim]
    have : 0 ≤ ∑ z, μ₀ z * pathA T r θ (ξ₀ z) i j x :=
      Finset.sum_nonneg fun z _ ↦ mul_nonneg (hμ₀ z) (pathA_nonneg _ _ _)
    linarith
  · intro x hx
    refine (herr₀ x hx).trans ?_
    rw [Fintype.sum_option]
    simp only [μ, ξ, Option.elim]
    have h1 := pathA_nonneg (T := T) (r := r) (θ := θ) (x := x) (0 : Fin N → ℝ) i j
    have h2 : 0 ≤ eps N k σ := eps_nonneg h.sigma_nonneg
    have := mul_nonneg h2 h1
    linarith

/-- For one expert there is nothing to transfer. -/
theorem exists_xfer_self [NeZero N] (hr : 0 < r) (hσ : 0 ≤ σ) (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (i : Fin N) :
    Nonempty (Xfer T k r θ σ δ i i) := by
  have hom : ∀ z : Fin N → ℝ, 0 ≤ om θ i i z := fun z ↦ (mq_pos _ z).le
  have hK : ∀ x : ℕ → Fin N → ℝ, 0 ≤ pathK T r θ x := fun x ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ pathA_nonneg _ _ _
  have hε := eps_nonneg (N := N) (k := k) hσ
  refine ⟨⟨fun _ _ ↦ 0, fun _ _ _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ measurable_const, by simp, ?_,
    by simp, by simp,
    ?_, ?_, ?_, ?_⟩⟩
  · intro n _ x _
    simpa using hom _
  · intro n _ s _ u x _
    rw [abs_zero]
    exact mul_nonneg (by positivity) (hom _)
  · intro x _
    have := hK x
    have h1 : 0 ≤ 25000 * (θ * r) * pathK T r θ x := by positivity
    have h2 : 0 ≤ 1500 * (r + T / r) := by positivity
    simp only [zero_mul, Finset.sum_const_zero, mul_zero]
    linarith
  · intro x _
    refine le_of_eq (Finset.sum_eq_zero fun n _ ↦ ?_)
    simp [cut, walk_self, clamp]
  · intro x _
    have := hK x
    simp only [sub_self, mul_zero, Finset.sum_const_zero, abs_zero]
    positivity

end HonestForecasters
