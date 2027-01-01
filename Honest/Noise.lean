module

public import Honest.Walk

/-!
# Walks on estimated losses

The losses of every round are replaced by independent estimates with the same mean. The projected
parts of the walk on the estimates and of the walk on the losses are comparable.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

/-! ## Finite products of averages -/

section
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The average over independent choices, where `ω s = c` has the weight `p s c`. -/
def pE (p : ι → κ → ℝ) (φ : (ι → κ) → ℝ) : ℝ := ∑ ω, (∏ s, p s (ω s)) * φ ω

theorem sum_update_all (s : ι) (f : (ι → κ) → ℝ) :
    ∑ ω, ∑ c, f (Function.update ω s c) = Fintype.card κ * ∑ ω, f ω := by
  have h : Function.Involutive fun u : (ι → κ) × κ ↦ (Function.update u.1 s u.2, u.1 s) := by
    intro u; simp
  rw [← Fintype.sum_prod_type', Fintype.sum_bijective _ h.bijective _
    (fun u : (ι → κ) × κ ↦ f u.1) fun _ ↦ rfl, Fintype.sum_prod_type]
  simp [Finset.mul_sum]

/-- The average over the choice of `s` comes first. -/
theorem pE_split (p : ι → κ → ℝ) (s : ι) (φ : (ι → κ) → ℝ) : Fintype.card κ * pE p φ =
    ∑ ω, (∏ r ∈ Finset.univ.erase s, p r (ω r)) * ∑ c, p s c * φ (Function.update ω s c) := by
  rw [pE, ← sum_update_all s]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), Function.update_self,
    Finset.prod_congr rfl fun r hr ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hr)]]
  ring

variable [Nonempty κ] {p : ι → κ → ℝ}

/-- One may average over the choice of `s` first. -/
theorem pE_resample {s : ι} (hp : ∑ c, p s c = 1) (φ : (ι → κ) → ℝ) :
    pE p φ = pE p fun ω ↦ ∑ c, p s c * φ (Function.update ω s c) := by
  have hc : (Fintype.card κ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine mul_left_cancel₀ hc ?_
  rw [pE_split p s, pE_split p s]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  simp only [Function.update_idem, ← Finset.sum_mul, hp, one_mul]

omit [Nonempty κ] in
theorem pE_mono (hp : ∀ s c, 0 ≤ p s c) {φ ψ : (ι → κ) → ℝ} (h : ∀ ω, φ ω ≤ ψ ω) :
    pE p φ ≤ pE p ψ :=
  Finset.sum_le_sum fun ω _ ↦
    mul_le_mul_of_nonneg_left (h ω) (Finset.prod_nonneg fun s _ ↦ hp s _)

omit [Nonempty κ] in
theorem pE_const (hp : ∀ s, ∑ c, p s c = 1) (a : ℝ) : pE p (fun _ ↦ a) = a := by
  rw [pE, ← Finset.sum_mul, ← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
  simp [hp]

omit [Nonempty κ] in
theorem pE_add (φ ψ : (ι → κ) → ℝ) : pE p (fun ω ↦ φ ω + ψ ω) = pE p φ + pE p ψ := by
  simp only [pE, mul_add, Finset.sum_add_distrib]

omit [Nonempty κ] in
theorem pE_mul (a : ℝ) (φ : (ι → κ) → ℝ) : pE p (fun ω ↦ a * φ ω) = a * pE p φ := by
  simp only [pE, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

omit [Nonempty κ] in
theorem pE_sum {α : Type*} (A : Finset α) (φ : α → (ι → κ) → ℝ) :
    pE p (fun ω ↦ ∑ u ∈ A, φ u ω) = ∑ u ∈ A, pE p (φ u) := by
  simp only [pE, Finset.mul_sum]; exact Finset.sum_comm

end

/-! ## One round -/

variable {N : ℕ}

theorem norm_rot_sub_le (ξ v : Fin N → ℝ) {b : ℝ} (hv : ∀ h, |v h| ≤ b) :
    ‖rot ξ v - 1 + ((∑ h, ξ h * v h : ℝ) : ℂ) * Complex.I‖ ≤ 2 * (b * ∑ h, |ξ h|) ^ 2 := by
  set t := ∑ h, ξ h * v h with ht
  have h1 : |t| ≤ b * ∑ h, |ξ h| := by
    rw [Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun h _ ↦ ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hv h) (abs_nonneg _)
  have h2 : ‖((-t : ℝ) : ℂ) * Complex.I‖ = |t| := by simp
  have e : rot ξ v - 1 + (t : ℂ) * Complex.I =
      Complex.exp (((-t : ℝ) : ℂ) * Complex.I) - 1 - ((-t : ℝ) : ℂ) * Complex.I := by
    rw [rot, ← ht]; push_cast; ring
  have h3 : |t| ^ 2 ≤ (b * ∑ h, |ξ h|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [e]
  rcases le_total |t| 1 with h | h
  · have := Complex.norm_exp_sub_one_sub_id_le (h2.trans_le h)
    rw [h2] at this
    linarith [sq_nonneg |t|]
  · refine (norm_sub_le _ _).trans ?_
    have h4 : ‖Complex.exp (((-t : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |t| := by
      rw [mul_comm]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [norm_neg, Real.norm_eq_abs]
    rw [h2]
    nlinarith

open scoped InnerProductSpace in
/-- Replacing the losses of one round by an estimate hardly changes the average squared distance
of two walks, as the error of the estimate has mean zero. -/
theorem noise_step {κ : Type*} [Fintype κ] {w : κ → ℝ} {Y : κ → Fin N → ℝ} {x : Fin N → ℝ}
    (hw : ∀ c, 0 ≤ w c) (h1 : ∑ c, w c = 1) (hY : ∀ c h, Y c h ∈ Set.Icc (0 : ℝ) 3)
    (hx : ∀ h, x h ∈ Set.Icc (0 : ℝ) 1) (hm : ∀ h, ∑ c, w c * Y c h = x h)
    (ξ : Fin N → ℝ) (i j : Fin N) {r s : ℂ} {L : ℝ} (hs : ‖s‖ ≤ L) (hrs : ‖r - s‖ ≤ 2 * L) :
    ∑ c, w c * ‖(r + ((x i - x j : ℝ) : ℂ)) -
      rot ξ (Y c - x) * (s + ((Y c i - Y c j : ℝ) : ℂ))‖ ^ 2 ≤
      ‖r - s‖ ^ 2 + 100 * (1 + L * ∑ h, |ξ h|) ^ 2 := by
  set m := ∑ h, |ξ h| with hmdef
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun h _ ↦ abs_nonneg _
  have hL : 0 ≤ L := (norm_nonneg s).trans hs
  let ζ : κ → ℂ := fun c ↦
    rot ξ (Y c - x) * (s + ((Y c i - Y c j : ℝ) : ℂ)) - (s + ((x i - x j : ℝ) : ℂ))
  have hδ : ∀ c h, |(Y c - x) h| ≤ 3 := fun c h ↦ by
    have h1 := hY c h
    have h2 := hx h
    simp only [Pi.sub_apply]
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hb : ∀ c, |Y c i - Y c j| ≤ 3 := fun c ↦ by
    have h1 := hY c i
    have h2 := hY c j
    exact abs_le.2 ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
  have hr1 := fun c ↦ norm_rot_sub_one_le ξ (Y c - x) (hδ c)
  have hr2 : ∀ c, ‖rot ξ (Y c - x) - 1‖ ≤ 2 := fun c ↦ by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_rot, norm_one]; norm_num
  have hbn : ∀ c, ‖((Y c i - Y c j : ℝ) : ℂ)‖ ≤ 3 := fun c ↦ by
    rw [Complex.norm_real]; exact hb c
  -- the size of the error
  have hζ : ∀ c, ‖ζ c‖ ≤ 3 * (L * m) + 10 := by
    intro c
    have e : ζ c = (rot ξ (Y c - x) - 1) * s + (rot ξ (Y c - x) - 1) * ((Y c i - Y c j : ℝ) : ℂ) +
        (((Y c i - Y c j) - (x i - x j) : ℝ) : ℂ) := by
      simp only [ζ]; push_cast; ring
    rw [e]
    have h1 : ‖(rot ξ (Y c - x) - 1) * s‖ ≤ 3 * m * L := by
      rw [norm_mul]; exact mul_le_mul (hr1 c) hs (norm_nonneg _) (by positivity)
    have h2 : ‖(rot ξ (Y c - x) - 1) * ((Y c i - Y c j : ℝ) : ℂ)‖ ≤ 2 * 3 := by
      rw [norm_mul]; exact mul_le_mul (hr2 c) (hbn c) (norm_nonneg _) (by norm_num)
    have h3 : ‖(((Y c i - Y c j) - (x i - x j) : ℝ) : ℂ)‖ ≤ 4 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have h1 := abs_le.1 (hb c)
      have h2 := hx i
      have h3 := hx j
      exact abs_le.2 ⟨by linarith [h1.1, h2.2, h3.1], by linarith [h1.2, h2.1, h3.2]⟩
    linarith [norm_add₃_le (a := (rot ξ (Y c - x) - 1) * s)
      (b := (rot ξ (Y c - x) - 1) * ((Y c i - Y c j : ℝ) : ℂ))
      (c := (((Y c i - Y c j) - (x i - x j) : ℝ) : ℂ))]
  -- its mean
  have hmean : ‖∑ c, (w c : ℂ) * ζ c‖ ≤ 18 * (m ^ 2 * L) + 9 * m := by
    have hz : ∀ g : Fin N → ℝ, ∑ c, w c * ∑ h, g h * (Y c - x) h = 0 := by
      intro g
      calc _ = ∑ h, g h * (∑ c, w c * Y c h - (∑ c, w c) * x h) := by
            simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun c _ ↦ by
              simp only [Pi.sub_apply]; ring
        _ = 0 := by simp [hm, h1]
    have hz1 : ∑ c, (w c : ℂ) * ((∑ h, ξ h * (Y c - x) h : ℝ) : ℂ) = 0 := by
      exact_mod_cast hz ξ
    have hz2 : ∑ c, (w c : ℂ) * (((Y c i - Y c j) - (x i - x j) : ℝ) : ℂ) = 0 := by
      have h2 : ∑ c, w c * ((Y c i - Y c j) - (x i - x j)) =
          (∑ c, w c * Y c i - ∑ c, w c * Y c j) - (∑ c, w c) * (x i - x j) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hm, hm, h1, one_mul, sub_self] at h2
      exact_mod_cast h2
    have e : ∑ c, (w c : ℂ) * ζ c = ∑ c, (w c : ℂ) *
        ((rot ξ (Y c - x) - 1 + ((∑ h, ξ h * (Y c - x) h : ℝ) : ℂ) * Complex.I) * s +
          (rot ξ (Y c - x) - 1) * ((Y c i - Y c j : ℝ) : ℂ)) := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      calc _ = ∑ c, ((w c : ℂ) * (((Y c i - Y c j) - (x i - x j) : ℝ) : ℂ) -
            (w c : ℂ) * ((∑ h, ξ h * (Y c - x) h : ℝ) : ℂ) * (Complex.I * s)) :=
            Finset.sum_congr rfl fun c _ ↦ by simp only [ζ]; push_cast; ring
        _ = 0 := by rw [Finset.sum_sub_distrib, hz2, ← Finset.sum_mul, hz1]; ring
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ c, w c * (18 * (m ^ 2 * L) + 9 * m) := by
          refine Finset.sum_le_sum fun c _ ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw c)]
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (hw c)
          have h2 := mul_le_mul (norm_rot_sub_le ξ (Y c - x) (hδ c)) hs (norm_nonneg _)
            (by positivity)
          have h3 := mul_le_mul (hr1 c) (hbn c) (norm_nonneg _) (by positivity)
          rw [norm_mul, norm_mul]
          linarith
      _ = _ := by rw [← Finset.sum_mul, h1, one_mul]
  have e : ∀ c, w c * ‖(r + ((x i - x j : ℝ) : ℂ)) -
      rot ξ (Y c - x) * (s + ((Y c i - Y c j : ℝ) : ℂ))‖ ^ 2 =
      w c * ‖r - s‖ ^ 2 - 2 * ⟪r - s, (w c : ℂ) * ζ c⟫_ℝ + w c * ‖ζ c‖ ^ 2 := by
    intro c
    have h2 := norm_sub_sq_real (r - s) (ζ c)
    have h3 : (r + ((x i - x j : ℝ) : ℂ)) - rot ξ (Y c - x) * (s + ((Y c i - Y c j : ℝ) : ℂ)) =
        r - s - ζ c := by simp only [ζ]; ring
    have h4 : (w c : ℂ) * ζ c = w c • ζ c := (Complex.real_smul).symm
    rw [h3, h2, h4, real_inner_smul_right]; ring
  rw [Finset.sum_congr rfl fun c _ ↦ e c, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, h1, one_mul, ← Finset.mul_sum, ← inner_sum]
  have h2 : ∑ c, w c * ‖ζ c‖ ^ 2 ≤ (3 * (L * m) + 10) ^ 2 := by
    calc _ ≤ ∑ c, w c * (3 * (L * m) + 10) ^ 2 := Finset.sum_le_sum fun c _ ↦
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hζ c) 2) (hw c)
      _ = _ := by rw [← Finset.sum_mul, h1, one_mul]
  have h3 : -⟪r - s, ∑ c, (w c : ℂ) * ζ c⟫_ℝ ≤ 2 * L * (18 * (m ^ 2 * L) + 9 * m) :=
    ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans
      (mul_le_mul hrs hmean (norm_nonneg _) (by positivity))
  have h4 : 0 ≤ L * m := by positivity
  nlinarith

end HonestForecasters
