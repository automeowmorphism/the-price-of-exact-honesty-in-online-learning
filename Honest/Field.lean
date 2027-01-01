module

public import Honest.BaseSlope
public import Honest.Words
public import Honest.Followed

/-!
# The error field

The difference between the averages with the estimates of the two experts and with the losses. All
its derivatives are small, with the weight of every coordinate that occurs in the derivative.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

open scoped ContDiff

variable {N : ℕ} {η θ a σ C : ℝ} {T M k : ℕ} {F f g : (Fin N → ℝ) → ℝ}

/-! ## Derivatives along words -/

theorem Good.word {d : ℕ} {c : ℕ → ℝ} (hg : ContDiff ℝ ∞ g) (w : List (Fin N))
    (H : Good (d + w.length) c F g) : Good d (fun l ↦ c (l + w.length)) F (Dw w g) := by
  induction w generalizing c g with
  | nil => exact H
  | cons h w ih =>
    rw [← Dw_D hg]
    have h1 := ih (contDiff_D hg _) (H.2.2 (bv h 1) fun j ↦ by
      have := bv_mem h j
      exact abs_le.2 ⟨by linarith [this.1], this.2⟩)
    exact h1

theorem gc_add_le (ha : 0 ≤ a) (hC : 0 ≤ C) (m l : ℕ) :
    gc a C (l + m) ≤ gc (2 * a) (4 * C * ((2 * a) ^ m * m.factorial)) l := by
  have h1 : (l + m + 2).factorial ≤ 2 ^ (l + m + 2) * ((l + 2).factorial * m.factorial) := by
    rw [show l + m + 2 = (l + 2) + m by ring, ← Nat.add_choose_mul_factorial_mul_factorial,
      mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)
  have h2 : ((l + m + 2).factorial : ℝ) ≤ 2 ^ (l + m + 2) * ((l + 2).factorial * m.factorial) := by
    exact_mod_cast h1
  calc gc a C (l + m) ≤ C * a ^ (l + m) *
        (2 ^ (l + m + 2) * ((l + 2).factorial * m.factorial) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = _ := by rw [gc]; ring

/-- A derivative of order `m` costs a factor `m!` and doubles the rate. -/
theorem Dom.word (H : Dom a C F g) (ha : 0 ≤ a) (hC : 0 ≤ C) (hF : ∀ z, 0 ≤ F z)
    (hg : ContDiff ℝ ∞ g) (w : List (Fin N)) :
    Dom (2 * a) (4 * C * ((2 * a) ^ w.length * w.length.factorial)) F (Dw w g) := fun d ↦
  ((H (d + w.length)).word hg w).mono hF (gc_add_le ha hC _)

theorem Tiny.rate_le {b : ℝ} (h : Tiny η a T M σ) (hb : 0 ≤ b) (hba : b ≤ a) : Tiny η b T M σ :=
  ⟨h.eta, hb, le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hb hba 2) (by positivity)) (by positivity)) h.marks, h.le, h.rounds⟩

section
variable [NeZero N]

/-- One mark gains a factor `1 / T`. -/
theorem Dom.mark {B : Op N} {x : Fin N → ℝ} (H : Dom a C F g) (hF : Maj η F) (hC : 0 ≤ C)
    (h : Tiny η (2 * a) T M σ) (hM : 1 ≤ M) (hB : IsAvg B x) :
    Dom (2 * a) (σ * C) F fun z ↦ T * act (Lop (1 / N) x - B) g z := fun d ↦ by
  have ha : 0 ≤ a := by linarith [h.rate]
  have h1 := (mark_good (d := d) hB hF.nonneg hF.up (Real.exp_pos _).le
    (fun l ↦ gc_nonneg ha hC (l + 1)) (H 1).2.1 (H (d + 2)).2.2).const_mul T
  refine h1.mono hF.nonneg fun l ↦ ?_
  have h2 : (l + 1 + 1 + 2).factorial ≤ 12 * 2 ^ l * (l + 2).factorial := by
    rw [Nat.factorial_succ, Nat.factorial_succ, ← mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    induction l with
    | zero => norm_num
    | succ l ih => rw [pow_succ]; nlinarith
  have h2' : ((l + 1 + 1 + 2).factorial : ℝ) ≤ 12 * 2 ^ l * (l + 2).factorial := by
    exact_mod_cast h2
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h3 : Real.exp (9 * η) ≤ Real.exp (12 * η) := Real.exp_le_exp.2 (by linarith [h.eta])
  have h4 : 144 * Real.exp (9 * η) * a ^ 2 * T ≤ σ := by
    refine le_trans ?_ h.marks
    calc 144 * Real.exp (9 * η) * a ^ 2 * T ≤ 144 * Real.exp (12 * η) * (2 * a) ^ 2 * T := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) (by nlinarith)
            (by positivity) (by positivity)) (by positivity)
      _ = 144 * Real.exp (12 * η) * (2 * a) ^ 2 * (T * 1) := by ring
      _ ≤ _ := by gcongr
  rw [Nat.abs_cast]
  calc T * (12 * Real.exp (9 * η) * gc a C (l + 1 + 1))
      ≤ T * (12 * Real.exp (9 * η) *
          (C * a ^ (l + 1 + 1) * (12 * 2 ^ l * (l + 2).factorial / 2))) := by
        rw [gc]; gcongr
    _ = (144 * Real.exp (9 * η) * a ^ 2 * T) * (C * (2 * a) ^ l * ((l + 2).factorial / 2)) := by
        ring
    _ ≤ σ * (C * (2 * a) ^ l * ((l + 2).factorial / 2)) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = _ := by rw [gc]; ring

/-! ## The transfer between two experts -/

/-- The transfer between `i` and `j` at the rates `2 * θ` and `θ`. -/
def trf (θ : ℝ) (i j : Fin N) (z : Fin N → ℝ) : ℝ :=
  mq (two (2 * θ) θ i j) z - mq (two θ (2 * θ) i j) z

omit [NeZero N] in
theorem q_two_le [NeZero N] (θ : ℝ) (z : Fin N → ℝ) (i : Fin N) :
    q (2 * θ) z i ≤ N * q θ z i := by
  have h0 := sum_exp_pos θ z
  have h1 := sum_exp_pos (2 * θ) z
  have h2 : ∀ m, Real.exp (-(2 * θ) * z m) = Real.exp (-θ * z m) ^ 2 := fun m ↦ by
    rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  rw [q, q, ← mul_div_assoc, div_le_div_iff₀ h1 h0]
  simp only [h2] at h1 ⊢
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have h3 : ∀ m, Real.exp (-θ * z i) * Real.exp (-θ * z m) ≤
      (Real.exp (-θ * z i) ^ 2 + Real.exp (-θ * z m) ^ 2) / 2 := fun m ↦ by
    nlinarith [sq_nonneg (Real.exp (-θ * z i) - Real.exp (-θ * z m))]
  have h4 := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ h3 m
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib] at h4
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  have h5 := Finset.single_le_sum (f := fun m ↦ Real.exp (-θ * z m) ^ 2)
    (fun _ _ ↦ by positivity) (Finset.mem_univ i)
  have h6 : (∑ m, Real.exp (-θ * z m) ^ 2) ≤ N * ∑ m, Real.exp (-θ * z m) ^ 2 :=
    le_mul_of_one_le_left h1.le hN
  have h7 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ N by positivity)
  have h8 : Real.exp (-θ * z i) * ∑ m, Real.exp (-θ * z m) ≤
      N * ∑ m, Real.exp (-θ * z m) ^ 2 := by linarith
  calc _ = Real.exp (-θ * z i) * (Real.exp (-θ * z i) * ∑ m, Real.exp (-θ * z m)) := by ring
    _ ≤ Real.exp (-θ * z i) * (N * ∑ m, Real.exp (-θ * z m) ^ 2) :=
        mul_le_mul_of_nonneg_left h8 (Real.exp_pos _).le
    _ = _ := by ring

theorem contDiff_q (r : ℝ) (i : Fin N) : ContDiff ℝ ∞ fun z : Fin N → ℝ ↦ q r z i := by
  unfold q
  exact ContDiff.div (by fun_prop) (by fun_prop) fun z ↦ (sum_exp_pos r z).ne'

theorem contDiff_mq (J : List (ℝ × Fin N)) : ContDiff ℝ ∞ (mq J) := by
  induction J with
  | nil => simp only [funext (mq_nil (N := N))]; exact contDiff_const
  | cons p J ih => simp only [funext (mq_cons p J)]; exact (contDiff_q p.1 p.2).mul ih

theorem contDiff_trf (θ : ℝ) (i j : Fin N) : ContDiff ℝ ∞ (trf θ i j) :=
  (contDiff_mq _).sub (contDiff_mq _)

/-- The product of the weights of `i` and `a`. -/
abbrev om (θ : ℝ) (i a : Fin N) : (Fin N → ℝ) → ℝ := mq (two θ θ i a)

theorem q_le_one (r : ℝ) (z : Fin N → ℝ) (i : Fin N) : q r z i ≤ 1 := by
  rw [← sum_q r z]
  exact Finset.single_le_sum (f := fun m ↦ q r z m) (fun m _ ↦ (q_pos r z m).le)
    (Finset.mem_univ i)

omit [NeZero N] in
theorem om_eq (θ : ℝ) (i a : Fin N) (z : Fin N → ℝ) : om θ i a z = q θ z i * q θ z a := by
  simp [mq]

theorem om_le_one (θ : ℝ) (i a : Fin N) (z : Fin N → ℝ) : om θ i a z ≤ 1 := by
  rw [om_eq]
  exact (mul_le_of_le_one_left (q_pos _ _ _).le (q_le_one _ _ _)).trans (q_le_one _ _ _)

omit [NeZero N] in
theorem Dom.sub {C' : ℝ} (H : Dom a C F f) (H' : Dom a C' F g) (hF : ∀ z, 0 ≤ F z) :
    Dom a (C + C') F fun z ↦ f z - g z := by
  have := H.add (H'.const_mul (-1) hF) hF
  simpa [sub_eq_add_neg] using this

theorem dom_mq_om (hθ : 0 ≤ θ) (J : List (ℝ × Fin N)) (hJ : ∀ p ∈ J, p.1 ∈ Set.Icc 0 (2 * θ))
    (h3 : J.length ≤ 3) {i a : Fin N} {K : ℝ} (h : ∀ z, mq J z ≤ K * om θ i a z) :
    Dom (4 * θ) K (om θ i a) (mq J) := by
  have := (dom_mq (η := 2 * θ) (by linarith) J hJ h3).mono (by linarith) zero_le_one h
    fun z ↦ (mq_pos _ z).le
  rwa [one_mul, show 2 * (2 * θ) = 4 * θ by ring] at this

theorem mem_rates (hθ : 0 ≤ θ) : θ ∈ Set.Icc 0 (2 * θ) ∧ 2 * θ ∈ Set.Icc 0 (2 * θ) :=
  ⟨⟨hθ, by linarith⟩, ⟨by linarith, le_rfl⟩⟩

theorem dom_trf (hθ : 0 ≤ θ) (i j : Fin N) :
    Dom (4 * θ) (2 * N) (om θ i j) (trf θ i j) := by
  obtain ⟨h1, h2⟩ := mem_rates hθ
  have h3 := dom_mq_om hθ _ (two_mem h2 h1 i j) (by simp) (i := i) (a := j) (K := N) fun z ↦ by
    simp only [mq_cons, mq_nil, mul_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (q_two_le θ z i) (q_pos _ _ _).le
  have h4 := dom_mq_om hθ _ (two_mem h1 h2 i j) (by simp) (i := i) (a := j) (K := N) fun z ↦ by
    simp only [mq_cons, mq_nil, mul_one]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (q_two_le θ z j) (q_pos _ _ _).le
  have := h3.sub h4 fun z ↦ (mq_pos _ z).le
  rwa [← two_mul] at this

/-- The derivative in the loss of a third expert has the weight of that expert. -/
theorem D_two_ne {r r' : ℝ} {i j a : Fin N} (hi : a ≠ i) (hj : a ≠ j) :
    D (bv a 1) (mq (two r r' i j)) = fun z ↦ r * mq ((r, a) :: two r r' i j) z +
      r' * mq ((r', a) :: two r r' i j) z := by
  funext z
  have h1 : ∀ r : ℝ, ∑ b, q r z b * (bv a 1 : Fin N → ℝ) b = q r z a := fun r ↦ by
    simp [Pi.single_apply]
  have h2 : (bv a 1 : Fin N → ℝ) i = 0 := Pi.single_eq_of_ne hi.symm 1
  have h3 : (bv a 1 : Fin N → ℝ) j = 0 := Pi.single_eq_of_ne hj.symm 1
  rw [D_mq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, h1, h2, h3,
    mq_cons (r, a), mq_cons (r', a)]
  ring

theorem dom_D_trf (hθ : 0 ≤ θ) {i j a : Fin N} (hi : a ≠ i) (hj : a ≠ j) :
    Dom (4 * θ) (6 * θ * N ^ 2) (om θ i a) (D (bv a 1) (trf θ i j)) := by
  obtain ⟨h1, h2⟩ := mem_rates hθ
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hq : ∀ r, (r = θ ∨ r = 2 * θ) → ∀ z (m : Fin N), q r z m ≤ N * q θ z m := by
    rintro r (rfl | rfl) z m
    · exact le_mul_of_one_le_left (q_pos _ _ _).le hN
    · exact q_two_le θ z m
  have key : ∀ r r' s, (r = θ ∨ r = 2 * θ) → (r' = θ ∨ r' = 2 * θ) → (s = θ ∨ s = 2 * θ) →
      Dom (4 * θ) (N ^ 2) (om θ i a) (mq ((s, a) :: two r r' i j)) := by
    intro r r' s hr hr' hs
    have hm : ∀ r, (r = θ ∨ r = 2 * θ) → r ∈ Set.Icc 0 (2 * θ) := by
      rintro r (rfl | rfl)
      exacts [h1, h2]
    refine dom_mq_om hθ _ (fun p hp ↦ ?_) (by simp) fun z ↦ ?_
    · rcases List.mem_cons.1 hp with rfl | hp
      exacts [hm s hs, two_mem (hm r hr) (hm r' hr') i j p hp]
    · simp only [mq_cons, mq_nil, mul_one]
      calc q s z a * (q r z i * q r' z j) ≤ (N * q θ z a) * ((N * q θ z i) * 1) :=
            mul_le_mul (hq s hs z a) (mul_le_mul (hq r hr z i) (q_le_one _ _ _) (q_pos _ _ _).le
              (mul_nonneg (by positivity) (q_pos _ _ _).le))
              (mul_pos (q_pos _ _ _) (q_pos _ _ _)).le
              (mul_nonneg (by positivity) (q_pos _ _ _).le)
        _ = _ := by ring
  have hF : ∀ z, 0 ≤ om θ i a z := fun z ↦ (mq_pos _ z).le
  have hd : ∀ r r', (r = θ ∨ r = 2 * θ) → (r' = θ ∨ r' = 2 * θ) →
      Dom (4 * θ) ((r + r') * N ^ 2) (om θ i a) (D (bv a 1) (mq (two r r' i j))) := by
    intro r r' hr hr'
    have h0 : ∀ r, (r = θ ∨ r = 2 * θ) → 0 ≤ r := by rintro r (rfl | rfl) <;> linarith
    have := ((key r r' r hr hr' hr).const_mul r hF).add
      ((key r r' r' hr hr' hr').const_mul r' hF) hF
    rw [abs_of_nonneg (h0 r hr), abs_of_nonneg (h0 r' hr'), ← add_mul] at this
    rwa [D_two_ne hi hj]
  have e : D (bv a 1) (trf θ i j) = fun z ↦ D (bv a 1) (mq (two (2 * θ) θ i j)) z -
      D (bv a 1) (mq (two θ (2 * θ) i j)) z := by
    funext z
    change fderiv ℝ (fun z ↦ mq (two (2 * θ) θ i j) z - mq (two θ (2 * θ) i j) z) z _ = _
    rw [fderiv_fun_sub (differentiable_mq _ z) (differentiable_mq _ z)]
    rfl
  rw [e]
  have := (hd _ _ (.inr rfl) (.inl rfl)).sub (hd _ _ (.inl rfl) (.inr rfl)) hF
  rwa [show (2 * θ + θ) * (N : ℝ) ^ 2 + (θ + 2 * θ) * N ^ 2 = 6 * θ * N ^ 2 by ring] at this

/-- The derivatives of the transfer, with the weight of every coordinate that occurs. -/
theorem dom_word_trf (hθ : 0 ≤ θ) {i j a : Fin N} (w : List (Fin N)) (hi : a ≠ i)
    (ha : a = j ∨ a ∈ w) : Dom (8 * θ) (8 * N ^ 2 * ((8 * θ) ^ w.length * w.length.factorial))
      (om θ i a) (Dw w (trf θ i j)) := by
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast NeZero.one_le
  have hF : ∀ z, 0 ≤ om θ i a z := fun z ↦ (mq_pos _ z).le
  have mono : ∀ {C C'}, C ≤ C' → Dom (8 * θ) C (om θ i a) (Dw w (trf θ i j)) →
      Dom (8 * θ) C' (om θ i a) (Dw w (trf θ i j)) := fun h H d ↦
    (H d).mono hF fun l ↦ mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)
  by_cases haj : a = j
  · subst haj
    have h1 := (dom_trf hθ i a).word (by positivity) (by positivity) hF (contDiff_trf θ i a) w
    rw [show 2 * (4 * θ) = 8 * θ by ring] at h1
    refine mono (mul_le_mul_of_nonneg_right ?_ (by positivity)) h1
    nlinarith
  · have haw := ha.resolve_left haj
    have h1 := (dom_D_trf hθ hi haj).word (by positivity) (by positivity) hF
      (contDiff_D (contDiff_trf θ i j) _) (w.erase a)
    rw [show 2 * (4 * θ) = 8 * θ by ring, ← Dw_erase (contDiff_trf θ i j) haw] at h1
    refine mono ?_ h1
    have hl : w.length = (w.erase a).length + 1 := by
      rw [List.length_erase_of_mem haw]
      have := List.length_pos_of_mem haw; omega
    rw [hl, pow_succ (8 * θ)]
    have h2 : ((w.erase a).length.factorial : ℝ) ≤ ((w.erase a).length + 1).factorial := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ _)
    have h3 : 0 ≤ θ * N ^ 2 * (8 * θ) ^ (w.erase a).length := by positivity
    have h4 := mul_le_mul_of_nonneg_left h2 h3
    have h5 : 0 ≤ θ * N ^ 2 * (8 * θ) ^ (w.erase a).length *
      ((w.erase a).length + 1).factorial := by positivity
    linarith

/-! ## The field -/

/-- The difference between the two approximations after `n` rounds. -/
def fld (k : ℕ) (i j : Fin N) (x : ℕ → Fin N → ℝ) (n : ℕ) : Op N :=
  avgOp k i j x (Finset.range n) -
    E (fun s ↦ Lop (1 / N) (x s)) (fun s ↦ sh (x s) 1) (Finset.range n) (k + 1)

/-- The error field, centered at the cumulative losses. -/
def efld (θ : ℝ) (k : ℕ) (i j : Fin N) (x : ℕ → Fin N → ℝ) (n : ℕ) : (Fin N → ℝ) → ℝ :=
  act (sh (-cum x n) 1 * fld k i j x n) (trf θ i j)

theorem contDiff_efld (θ : ℝ) (k : ℕ) (i j : Fin N) (x : ℕ → Fin N → ℝ) (n : ℕ) :
    ContDiff ℝ ∞ (efld θ k i j x n) := contDiff_act _ (contDiff_trf θ i j)

theorem Dw_efld (θ : ℝ) (k : ℕ) (i j : Fin N) (x : ℕ → Fin N → ℝ) (n : ℕ) (w : List (Fin N))
    (z : Fin N → ℝ) : Dw w (efld θ k i j x n) z =
      act (fld k i j x n) (Dw w (trf θ i j)) (z - cum x n) := by
  rw [efld, Dw_act _ (contDiff_trf θ i j), act_mul, act_sh, one_mul, sub_eq_add_neg]

/-- The size of the error field. -/
def eps (N k : ℕ) (σ : ℝ) : ℝ := 17 * N ^ 2 * ((k + 1) * σ ^ (k + 1))

section
variable {i j b : Fin N} {x : ℕ → Fin N → ℝ} (h : Tiny θ (16 * θ) T (k + 1) σ) (hij : i ≠ j)
  (hx : ∀ s, ∀ m, x s m ∈ Set.Icc (0 : ℝ) 1)
include h hij hx

theorem abs_Dw_efld_le {n : ℕ} (hn : n ≤ T) (w : List (Fin N)) (hi : b ≠ i) (hb : b = j ∨ b ∈ w)
    (z : Fin N → ℝ) : |Dw w (efld θ k i j x n) z| ≤
      eps N k σ * ((8 * θ) ^ w.length * w.length.factorial) * om θ i b z := by
  have hθ := h.eta
  have hσ := h.sigma_nonneg
  have h' := h.rate_le (b := 8 * θ) (by positivity) (by linarith)
  have h1 := (dom_word_trf hθ w hi hb).act_E_sub_le (maj_two hθ ⟨hθ, le_rfl⟩ ⟨hθ, le_rfl⟩ i b)
    (by positivity) h' le_rfl (A := Finset.range n) (by simpa using hn)
    (P := fun s ↦ est i j (x s)) (Q := fun s ↦ sh (x s) 1) (fun s _ ↦ isAvg_est hij (hx s))
    (fun s _ ↦ isAvg_sh (hx s)) (fun s _ ↦ hx s) (z - cum x n)
  rw [Dw_efld, fld, map_sub, LinearMap.sub_apply, Pi.sub_apply]
  refine h1.trans ?_
  rw [show z - cum x n + ∑ s ∈ Finset.range n, x s = z by simp [cum], eps]
  have h2 : 0 ≤ N ^ 2 * ((8 * θ) ^ w.length * w.length.factorial) *
      ((k + 1) * σ ^ (k + 1)) * om θ i b z := mul_nonneg (by positivity) (mq_pos _ z).le
  linarith

/-- The field changes little in one round. -/
theorem abs_Dw_efld_succ_le {n : ℕ} (hn : n < T) (w : List (Fin N)) (z : Fin N → ℝ) :
    T * |Dw w (efld θ k i j x (n + 1)) z - Dw w (efld θ k i j x n) z| ≤
      eps N k σ * ((8 * θ) ^ w.length * w.length.factorial) := by
  have hθ := h.eta
  have hσ := h.sigma_nonneg
  have h' := h.rate_le (b := 8 * θ) (by positivity) (by linarith)
  set g := Dw w (trf θ i j) with hg
  set C : ℝ := 8 * N ^ 2 * ((8 * θ) ^ w.length * w.length.factorial) with hC
  have hC0 : 0 ≤ C := by positivity
  have hd : Dom (8 * θ) C (om θ i j) g := dom_word_trf hθ w hij.symm (.inl rfl)
  have hF : Maj θ (om θ i j) := maj_two hθ ⟨hθ, le_rfl⟩ ⟨hθ, le_rfl⟩ i j
  set P : ℕ → Op N := fun s ↦ est i j (x s)
  set H : ℕ → Op N := fun s ↦ sh (x s) 1
  set L : ℕ → Op N := fun s ↦ Lop (1 / N) (x s)
  have hP : ∀ s, IsAvg (P s) (x s) := fun s ↦ isAvg_est hij (hx s)
  have hH : ∀ s, IsAvg (H s) (x s) := fun s ↦ isAvg_sh (hx s)
  set A := Finset.range n
  have hA : A.card ≤ T := by simpa [A] using hn.le
  have e : fld k i j x (n + 1) = H n * fld k i j x n + ((L n - H n) * fld k i j x n -
      (L n - P n) * U L P A k + (L n - H n) * U L H A k) := by
    rw [fld, avgOp, Finset.range_add_one, E_insert' _ _ (by simp), E_insert' _ _ (by simp), fld,
      avgOp]
    ring
  set z' := z - cum x (n + 1)
  have e1 : Dw w (efld θ k i j x (n + 1)) z - Dw w (efld θ k i j x n) z =
      act (fld k i j x n) (act (L n - H n) g) z' - act ((L n - P n) * U L P A k) g z' +
        act ((L n - H n) * U L H A k) g z' := by
    rw [Dw_efld, Dw_efld, ← hg, e, map_add, map_add, map_sub, LinearMap.add_apply,
      LinearMap.add_apply, LinearMap.sub_apply, Pi.add_apply, Pi.add_apply, Pi.sub_apply,
      act_mul (H n), act_sh, one_mul, act_mul (L n - H n) (fld k i j x n), act_mul_comm (L n - H n)]
    rw [show z - cum x (n + 1) + x n = z - cum x n by rw [cum_succ]; abel]
    ring
  have h1 : T * |act (fld k i j x n) (act (L n - H n) g) z'| ≤
      101 / 50 * (σ * C) * ((k + 1) * σ ^ (k + 1)) := by
    have h2 := (hd.mark hF hC0 (T := T) (M := k + 1)
      (by rwa [show 2 * (8 * θ) = 16 * θ by ring]) (by omega) (hH n)).act_E_sub_le hF
      (by positivity) (by rwa [show 2 * (8 * θ) = 16 * θ by ring]) le_rfl (A := A) hA
      (fun s _ ↦ hP s) (fun s _ ↦ hH s) (fun s _ ↦ hx s) z'
    rw [act_smul_fun, act_smul_fun, ← mul_sub, abs_mul, Nat.abs_cast] at h2
    rw [fld, map_sub, LinearMap.sub_apply, Pi.sub_apply]
    exact h2.trans (mul_le_of_le_one_right (by positivity) (om_le_one _ _ _ _))
  have h3 : ∀ B : ℕ → Op N, (∀ s, IsAvg (B s) (x s)) →
      T * |act ((L n - B n) * U L B A k) g z'| ≤ 101 / 100 * C * ((k + 1) * σ ^ (k + 1)) := by
    intro B hB
    have h4 := hd.act_mark_U_le hF hC0 h' hA (fun s _ ↦ hB s) (fun s _ ↦ hx s) (k := k) (hB n)
      (hx n) z'
    have h5 := h'.mul_choose_cost (k := k) (n := A.card) le_rfl hA
    have h6 : 0 ≤ (A.card.choose k : ℝ) * mcost θ (8 * θ) (k + 1) :=
      mul_nonneg (by positivity) (mcost_nonneg _ _ _)
    calc _ ≤ T * (A.card.choose k * mcost θ (8 * θ) (k + 1) * (101 / 100 * C * 1)) :=
          mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (om_le_one _ _ _ _) (by positivity)) h6)) (by positivity)
      _ = T * (A.card.choose k * mcost θ (8 * θ) (k + 1)) * (101 / 100 * C) := by ring
      _ ≤ (k + 1) * σ ^ (k + 1) * (101 / 100 * C) :=
          mul_le_mul_of_nonneg_right h5 (by positivity)
      _ = _ := by ring
  have h7 := h3 P hP
  have h8 := h3 H hH
  rw [e1]
  have h9 := abs_add_le (act (fld k i j x n) (act (L n - H n) g) z' -
    act ((L n - P n) * U L P A k) g z') (act ((L n - H n) * U L H A k) g z')
  have h10 := abs_sub (act (fld k i j x n) (act (L n - H n) g) z')
    (act ((L n - P n) * U L P A k) g z')
  have h11 := mul_le_mul_of_nonneg_left (h9.trans (add_le_add_left h10 _))
    (show (0 : ℝ) ≤ T by positivity)
  refine h11.trans ?_
  have h12 : σ * (C * ((k + 1) * σ ^ (k + 1))) ≤ 1 / 50 * (C * ((k + 1) * σ ^ (k + 1))) :=
    mul_le_mul_of_nonneg_right h.le (by positivity)
  have h13 : eps N k σ * ((8 * θ) ^ w.length * w.length.factorial) =
      17 / 8 * (C * ((k + 1) * σ ^ (k + 1))) := by rw [eps, hC]; ring
  have h14 : 0 ≤ C * ((k + 1) * σ ^ (k + 1)) := by positivity
  rw [h13]
  linarith

end

end

end HonestForecasters
