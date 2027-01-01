module

public import Mathlib

/-!
# Multilinear extension

A function of `n` points extends to a multilinear function of `n` finitely supported signed
weights on the points.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {X Y : Type*} {n : ℕ}

/-- Weights on the rounds. -/
abbrev Wts (X : Type*) (n : ℕ) := MultilinearMap (RingHom.id ℝ) (fun _ : Fin n ↦ X →₀ ℝ) ℝ

/-- The multilinear extension. -/
def ml : (n : ℕ) → ((Fin n → X) → ℝ) → Wts X n
  | 0, F => MultilinearMap.constOfIsEmpty _ _ (F Fin.elim0)
  | n + 1, F =>
    (Finsupp.linearCombination ℝ fun x ↦ ml n fun h ↦ F (Fin.cons x h)).uncurryLeft

/-- Point masses at the points `h`. -/
abbrev pts (h : Fin n → X) : Fin n → X →₀ ℝ := fun s ↦ Finsupp.single (h s) 1

theorem ml_succ (F : (Fin (n + 1) → X) → ℝ) (μ : Fin (n + 1) → X →₀ ℝ) :
    ml (n + 1) F μ =
      (μ 0).sum fun x c ↦ c * ml n (fun h ↦ F (Fin.cons x h)) (Fin.tail μ) := by
  rw [ml, LinearMap.uncurryLeft_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    sum_apply]
  rfl

theorem ml_pts (F : (Fin n → X) → ℝ) (h : Fin n → X) : ml n F (pts h) = F h := by
  induction n with
  | zero => exact congrArg F (Subsingleton.elim _ _)
  | succ n ih =>
    rw [ml_succ, Finsupp.sum_single_index (by simp), one_mul]
    refine (ih _ (Fin.tail h)).trans ?_
    rw [Fin.cons_self_tail]

theorem ml_const (a : ℝ) (μ : Fin n → X →₀ ℝ) :
    ml n (fun _ ↦ a) μ = a * ∏ s, (μ s).sum fun _ c ↦ c := by
  induction n with
  | zero => simp [ml]
  | succ n ih =>
    rw [ml_succ, Fin.prod_univ_succ]
    simp only [ih]
    rw [Finsupp.sum, ← Finset.sum_mul, Finsupp.sum]
    simp only [Fin.tail]; ring

/-- Expansion in one slot. -/
theorem slot_sum (Φ : Wts X n) (μ : Fin n → X →₀ ℝ) (s : Fin n) (ν : X →₀ ℝ) :
    Φ (Function.update μ s ν) =
      ν.sum fun x c ↦ c * Φ (Function.update μ s (Finsupp.single x 1)) := by
  have h := map_finsuppSum (Φ.toLinearMap μ s) ν fun x c ↦ Finsupp.single x c
  rw [Finsupp.sum_single] at h
  refine h.trans (Finsupp.sum_congr fun x _ ↦ ?_)
  have e : Finsupp.single x (ν x) = ν x • Finsupp.single x (1 : ℝ) := by simp
  rw [e, map_smul]; rfl

theorem piecewise_update (V : Finset (Fin n)) {v : Fin n} (hv : v ∉ V) (h : Fin n → X) (x : X)
    (μ : Fin n → X →₀ ℝ) :
    V.piecewise (pts h) (Function.update μ v (Finsupp.single x 1)) =
      (insert v V).piecewise (pts (Function.update h v x)) μ := by
  funext u
  by_cases hu : u = v
  · subst hu; simp [Finset.piecewise, hv, pts]
  · by_cases hV : u ∈ V <;> simp [Finset.piecewise, hu, hV, pts]

/-- A multilinear function vanishes if it vanishes on point masses in the slots of `V`. -/
theorem eq_zero_of_pts (Φ : Wts X n) (V : Finset (Fin n)) (μ : Fin n → X →₀ ℝ)
    (H : ∀ h : Fin n → X, Φ (V.piecewise (pts h) μ) = 0) : Φ μ = 0 := by
  induction V using Finset.induction_on generalizing μ with
  | empty =>
    by_cases hX : Nonempty (Fin n → X)
    · simpa using H hX.some
    · have : ∃ s : Fin n, IsEmpty X := by
        by_contra hc
        push Not at hc
        exact hX ⟨fun s ↦ (hc s).some⟩
      obtain ⟨s, hs⟩ := this
      exact Φ.map_coord_zero s (Subsingleton.elim _ _)
  | insert v V hv ih =>
    rw [← Function.update_eq_self v μ, slot_sum]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    beta_reduce
    rw [ih, mul_zero]
    intro h
    rw [piecewise_update V hv]
    exact H _

/-- A multilinear function is nonnegative on nonnegative weights if it is so on point masses. -/
theorem nonneg_of_pts (Φ : Wts X n) (V : Finset (Fin n)) (μ : Fin n → X →₀ ℝ)
    (hμ : ∀ v ∈ V, ∀ x, 0 ≤ μ v x)
    (H : ∀ h : Fin n → X, 0 ≤ Φ (V.piecewise (pts h) μ)) : 0 ≤ Φ μ := by
  induction V using Finset.induction_on generalizing μ with
  | empty =>
    by_cases hX : Nonempty (Fin n → X)
    · simpa using H hX.some
    · have : ∃ s : Fin n, IsEmpty X := by
        by_contra hc
        push Not at hc
        exact hX ⟨fun s ↦ (hc s).some⟩
      obtain ⟨s, hs⟩ := this
      exact (Φ.map_coord_zero s (Subsingleton.elim _ _)).ge
  | insert v V hv ih =>
    rw [← Function.update_eq_self v μ, slot_sum]
    refine Finset.sum_nonneg fun x _ ↦
      mul_nonneg (hμ v (Finset.mem_insert_self _ _) x) (ih _ (fun u hu y ↦ ?_) fun h ↦ ?_)
    · rw [Function.update_of_ne (show u ≠ v by rintro rfl; exact hv hu)]
      exact hμ u (Finset.mem_insert_of_mem hu) y
    · rw [piecewise_update V hv]
      exact H _

/-- Multilinear functions that agree on point masses are equal. -/
theorem eq_of_pts {Φ Ψ : Wts X n} (H : ∀ h, Φ (pts h) = Ψ (pts h)) (μ : Fin n → X →₀ ℝ) :
    Φ μ = Ψ μ := by
  have := eq_zero_of_pts (Φ - Ψ) Finset.univ μ fun h ↦ by
    rw [Finset.piecewise_univ, sub_apply, H, sub_self]
  rwa [sub_apply, sub_eq_zero] at this

theorem ml_sum {ι : Type*} (S : Finset ι) (a : ι → ℝ) (F : ι → (Fin n → X) → ℝ)
    (μ : Fin n → X →₀ ℝ) :
    ml n (fun h ↦ ∑ i ∈ S, a i * F i h) μ = ∑ i ∈ S, a i * ml n (F i) μ := by
  have := eq_of_pts (Φ := ml n (fun h ↦ ∑ i ∈ S, a i * F i h)) (Ψ := ∑ i ∈ S, a i • ml n (F i))
    (fun h ↦ by simp [ml_pts]) μ
  rw [this]
  simp

/-- Probability weights. -/
structure IsProb (ν : X →₀ ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ ν x
  mass : (ν.sum fun _ c ↦ c) = 1

theorem isProb_single (x : X) : IsProb (Finsupp.single x (1 : ℝ)) :=
  ⟨fun y ↦ by classical rw [Finsupp.single_apply]; split_ifs <;> norm_num, by simp⟩

theorem ml_mono {F G : (Fin n → X) → ℝ} (h : ∀ x, F x ≤ G x) {μ : Fin n → X →₀ ℝ}
    (hμ : ∀ s, IsProb (μ s)) : ml n F μ ≤ ml n G μ := by
  have := nonneg_of_pts (ml n G - ml n F) Finset.univ μ (fun v _ ↦ (hμ v).nonneg) fun h' ↦ by
    rw [Finset.piecewise_univ, sub_apply, ml_pts, ml_pts]; linarith [h h']
  rw [sub_apply] at this
  linarith

theorem ml_const_prob (a : ℝ) {μ : Fin n → X →₀ ℝ} (hμ : ∀ s, IsProb (μ s)) :
    ml n (fun _ ↦ a) μ = a := by
  rw [ml_const, Finset.prod_eq_one fun s _ ↦ (hμ s).mass, mul_one]

theorem ml_mem {F : (Fin n → X) → ℝ} (h : ∀ x, F x ∈ Set.Icc (0 : ℝ) 1) {μ : Fin n → X →₀ ℝ}
    (hμ : ∀ s, IsProb (μ s)) : ml n F μ ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · rw [← ml_const_prob 0 hμ]; exact ml_mono (fun x ↦ (h x).1) hμ
  · rw [← ml_const_prob 1 hμ]; exact ml_mono (fun x ↦ (h x).2) hμ

/-- Replace each point by weights on points of another type. -/
def bind (ρ : Y → X →₀ ℝ) : (Y →₀ ℝ) →ₗ[ℝ] X →₀ ℝ := Finsupp.linearCombination ℝ ρ

theorem bind_single (ρ : Y → X →₀ ℝ) (y : Y) : bind ρ (Finsupp.single y 1) = ρ y := by
  simp [bind]

theorem ml_bind (F : (Fin n → X) → ℝ) (ρ : Y → X →₀ ℝ) (μ : Fin n → Y →₀ ℝ) :
    ml n F (fun s ↦ bind ρ (μ s)) = ml n (fun h ↦ ml n F fun s ↦ ρ (h s)) μ := by
  have := eq_of_pts (Φ := (ml n F).compLinearMap fun _ ↦ bind ρ)
    (Ψ := ml n (fun h ↦ ml n F fun s ↦ ρ (h s))) (fun h ↦ by
      rw [ml_pts, MultilinearMap.compLinearMap_apply]
      simp only [bind_single]) μ
  rwa [MultilinearMap.compLinearMap_apply] at this

/-- Two families of weights that agree in every slot give the same value. -/
theorem congr_slots (Φ : Wts X n) (a b : Fin n → X →₀ ℝ)
    (H : ∀ s μ, Φ (Function.update μ s (a s)) = Φ (Function.update μ s (b s))) : Φ a = Φ b := by
  have key : ∀ V : Finset (Fin n), Φ (V.piecewise a b) = Φ b := by
    intro V
    induction V using Finset.induction_on with
    | empty => simp
    | insert v V hv ih =>
      rw [Finset.piecewise_insert, H, ← ih]
      congr 1
      rw [Function.update_eq_iff]
      exact ⟨by simp [hv], fun _ _ ↦ rfl⟩
  simpa using key Finset.univ

/-- Averages of finitely many points in every slot. -/
theorem ml_finite {κ : Type*} [Fintype κ] (F : (Fin n → X) → ℝ) (w : Fin n → κ → ℝ)
    (x : Fin n → κ → X) :
    ml n F (fun s ↦ ∑ k, w s k • Finsupp.single (x s k) 1) =
      ∑ f : Fin n → κ, (∏ s, w s (f s)) * F fun s ↦ x s (f s) := by
  classical
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  exact congrArg _ (ml_pts F _)

theorem ml_eq_sum [Fintype X] (F : (Fin n → X) → ℝ) (μ : Fin n → X →₀ ℝ) :
    ml n F μ = ∑ h : Fin n → X, (∏ s, μ s (h s)) * F h := by
  have : μ = fun s ↦ ∑ x, μ s x • Finsupp.single x (1 : ℝ) := by
    funext s
    ext y
    classical
    simp
  conv_lhs => rw [this]
  exact ml_finite F (fun s x ↦ μ s x) fun _ x ↦ x

end HonestForecasters
