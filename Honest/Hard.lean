module

public import Honest.Limit

/-!
# The hard distribution

In each round there is a common fair sign `g`. Given `g` the bits are independent, and the bit of
expert `j` is one with probability `p j + g * S j * c`. So `p j` is the probability of a good bit,
and the unknown sign `S j` hides how the bit of `j` depends on `g`.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N T n : ℕ}

/-- The probability of the bit `a`, when a good bit has probability `x`. -/
def bern (x : ℝ) (a : Bool) : ℝ := if a then x else 1 - x

theorem bern_true (x : ℝ) : bern x true = x := rfl

theorem bern_false (x : ℝ) : bern x false = 1 - x := rfl

/-- Independent bits with the probabilities `x`. -/
def rowlaw (x : Fin N → ℝ) : Row N →₀ ℝ :=
  Finsupp.equivFunOnFinite.symm fun a ↦ ∏ j, bern (x j) (a j)

theorem rowlaw_apply (x : Fin N → ℝ) (a : Row N) : rowlaw x a = ∏ j, bern (x j) (a j) := rfl

theorem sum_rowlaw (x : Fin N → ℝ) : ∑ a, rowlaw x a = 1 := by
  have h := Finset.prod_univ_sum (fun _ : Fin N ↦ (Finset.univ : Finset Bool))
    fun j a ↦ bern (x j) a
  rw [Fintype.piFinset_univ] at h
  simp only [rowlaw_apply]
  rw [← h]
  simp [bern]

theorem isProb_rowlaw {x : Fin N → ℝ} (hx : ∀ j, x j ∈ Set.Icc (0 : ℝ) 1) :
    IsProb (rowlaw x) := by
  constructor
  · intro a
    rw [rowlaw_apply]
    refine Finset.prod_nonneg fun j _ ↦ ?_
    unfold bern
    split_ifs
    · exact (hx j).1
    · linarith [(hx j).2]
  · rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
    exact sum_rowlaw x

theorem slot_sum_row (Φ : Wts (Row N) n) (μ : Fin n → Row N →₀ ℝ) (s : Fin n) (ν : Row N →₀ ℝ) :
    Φ (Function.update μ s ν) =
      ∑ a, ν a * Φ (Function.update μ s (Finsupp.single a 1)) := by
  rw [slot_sum, Finsupp.sum_fintype _ _ fun _ ↦ zero_mul _]

/-- The difference of the rows in which only the bit of `i` is one or zero. -/
def Dl (i : Fin N) : Row N →₀ ℝ :=
  Finsupp.single (Function.update (fun _ ↦ false) i true) 1 -
    Finsupp.single (Function.update (fun _ ↦ false) i false) 1

theorem sub_eq_Dl (K : Kernel N T) (hn : n ≤ T) (i : Fin N) (μ : Fin n → Row N →₀ ℝ) (s : Fin n)
    (a : Row N) :
    ml n (K.P n i) (Function.update μ s (Finsupp.single (Function.update a i true) 1)) -
      ml n (K.P n i) (Function.update μ s (Finsupp.single (Function.update a i false) 1)) =
      ml n (K.P n i) (Function.update μ s (Dl i)) := by
  have key : ml n (K.P n i) (Function.update μ s
      (Finsupp.single (Function.update a i true) 1 -
        Finsupp.single (Function.update a i false) 1 - Dl i)) = 0 := by
    refine eq_zero_of_pts _ (Finset.univ.erase s) _ fun h ↦ ?_
    have e : ∀ ν : Row N →₀ ℝ, (Finset.univ.erase s).piecewise (pts h) (Function.update μ s ν) =
        Function.update (pts h) s ν := by
      intro ν
      funext u
      by_cases hu : u = s
      · subst hu; simp [Finset.piecewise]
      · simp [Finset.piecewise, hu]
    have e2 : ∀ c : Row N, Function.update (pts h) s (Finsupp.single c (1 : ℝ)) =
        pts (Function.update h s c) := by
      intro c
      funext u
      by_cases hu : u = s
      · subst hu; simp [pts]
      · simp [pts, hu]
    rw [e, Dl, MultilinearMap.map_update_sub, MultilinearMap.map_update_sub,
      MultilinearMap.map_update_sub, e2, e2, e2, e2, ml_pts, ml_pts, ml_pts, ml_pts]
    exact sub_eq_zero.2 (K.dif_eq n hn i h s a _)
  rw [MultilinearMap.map_update_sub, MultilinearMap.map_update_sub] at key
  linarith

theorem prod_bern_update (x : Fin N → ℝ) (i : Fin N) (y : ℝ) (a : Row N) (c : Bool) :
    ∏ j, bern (Function.update x i y j) (Function.update a i c j) =
      bern y c * ∏ j ∈ Finset.univ.erase i, bern (x j) (a j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  have := Finset.ne_of_mem_erase hj
  rw [Function.update_of_ne this, Function.update_of_ne this]

/-- The probability of `i` is affine in the probability of its bit, whatever the coupling. -/
theorem ml_rowlaw_update (K : Kernel N T) (hn : n ≤ T) (i : Fin N) (μ : Fin n → Row N →₀ ℝ)
    (s : Fin n) (x : Fin N → ℝ) (y : ℝ) :
    ml n (K.P n i) (Function.update μ s (rowlaw (Function.update x i y))) =
      ml n (K.P n i) (Function.update μ s (rowlaw (Function.update x i 0) + y • Dl i)) := by
  rw [MultilinearMap.map_update_add, MultilinearMap.map_update_smul, RingHom.id_apply, smul_eq_mul]
  set B := ml n (K.P n i) (Function.update μ s (Dl i)) with hB
  let φ : Row N → ℝ := fun a ↦ ml n (K.P n i) (Function.update μ s (Finsupp.single a 1))
  let R : Row N → ℝ := fun a ↦ ∏ j ∈ Finset.univ.erase i, bern (x j) (a j)
  have hR : ∑ a, R a = 2 := by
    have h1 := sum_update i fun a : Row N ↦ rowlaw (Function.update x i 0) a
    simp only [rowlaw_apply, prod_bern_update] at h1
    have h2 := sum_rowlaw (Function.update x i 0)
    simp only [rowlaw_apply] at h2
    rw [h2] at h1
    simp only [Fintype.sum_bool, bern_true, bern_false, zero_mul, zero_add, sub_zero, one_mul,
      Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at h1
    exact h1
  have h1 : ∀ y : ℝ, 2 * ml n (K.P n i) (Function.update μ s (rowlaw (Function.update x i y))) =
      ∑ a, R a * φ (Function.update a i false) + 2 * (y * B) := by
    intro y
    have h2 := sum_update i fun a : Row N ↦ rowlaw (Function.update x i y) a * φ a
    simp only [rowlaw_apply, prod_bern_update] at h2
    rw [slot_sum_row]
    simp only [rowlaw_apply]
    rw [Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat] at h2
    refine h2.symm.trans ?_
    rw [← hR, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have h3 : φ (Function.update a i true) - φ (Function.update a i false) = B :=
      sub_eq_Dl K hn i μ s a
    simp only [Fintype.sum_bool, bern_true, bern_false]
    change y * R a * _ + (1 - y) * R a * _ = _
    rw [← h3]; ring
  have h2 := h1 y
  have h3 := h1 0
  linarith

/-! ## One round -/

/-- The sign of a bit. -/
def sgn (g : Bool) : ℝ := if g then 1 else -1

theorem sgn_sq (g : Bool) : sgn g * sgn g = 1 := by cases g <;> norm_num [sgn]

/-- The probabilities of good bits when the common sign is `g`. -/
def xg (p : Fin N → ℝ) (S : Fin N → Bool) (c : ℝ) (g : Bool) : Fin N → ℝ :=
  fun j ↦ p j + sgn g * (sgn (S j) * c)

/-- The law of the bits of a round. -/
def rl (p : Fin N → ℝ) (S : Fin N → Bool) (c : ℝ) : Row N →₀ ℝ :=
  ∑ g, (1 / 2 : ℝ) • rowlaw (xg p S c g)

/-- The law of the bits weighted with the common sign. -/
def rh (p : Fin N → ℝ) (S : Fin N → Bool) (c : ℝ) : Row N →₀ ℝ :=
  ∑ g, (1 / 2 * sgn g : ℝ) • rowlaw (xg p S c g)

/-- The parts of `rl` and `rh` that come from the experts other than `i`. -/
def rlo (i : Fin N) (p : Fin N → ℝ) (S : Fin N → Bool) (c : ℝ) : Row N →₀ ℝ :=
  ∑ g, (1 / 2 : ℝ) • rowlaw (Function.update (xg p S c g) i 0)

def rho' (i : Fin N) (p : Fin N → ℝ) (S : Fin N → Bool) (c : ℝ) : Row N →₀ ℝ :=
  ∑ g, (1 / 2 * sgn g : ℝ) • rowlaw (Function.update (xg p S c g) i 0)

variable {p : Fin N → ℝ} {S : Fin N → Bool} {c : ℝ}

theorem xg_update (i : Fin N) (y : ℝ) (σ : Bool) (g : Bool) :
    Function.update (xg (Function.update p i y) (Function.update S i σ) c g) i 0 =
      Function.update (xg p S c g) i 0 := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [xg, hj]

theorem rlo_update (i : Fin N) (y : ℝ) (σ : Bool) :
    rlo i (Function.update p i y) (Function.update S i σ) c = rlo i p S c := by
  simp only [rlo, xg_update]

theorem rho'_update (i : Fin N) (y : ℝ) (σ : Bool) :
    rho' i (Function.update p i y) (Function.update S i σ) c = rho' i p S c := by
  simp only [rho', xg_update]

section
variable (K : Kernel N T) (hn : n ≤ T) (i : Fin N)
include hn

theorem ml_xg (μ : Fin n → Row N →₀ ℝ) (s : Fin n) (g : Bool) :
    ml n (K.P n i) (Function.update μ s (rowlaw (xg p S c g))) =
      ml n (K.P n i) (Function.update μ s (rowlaw (Function.update (xg p S c g) i 0))) +
        (p i + sgn g * (sgn (S i) * c)) * ml n (K.P n i) (Function.update μ s (Dl i)) := by
  have h := ml_rowlaw_update K hn i μ s (xg p S c g) (xg p S c g i)
  rw [Function.update_eq_self, MultilinearMap.map_update_add, MultilinearMap.map_update_smul] at h
  exact h

theorem ml_rl (μ : Fin n → Row N →₀ ℝ) (s : Fin n) :
    ml n (K.P n i) (Function.update μ s (rl p S c)) =
      ml n (K.P n i) (Function.update μ s (rlo i p S c + p i • Dl i)) := by
  simp only [rl, rlo, Fintype.sum_bool, MultilinearMap.map_update_add,
    MultilinearMap.map_update_smul, RingHom.id_apply, smul_eq_mul, ml_xg K hn i]
  simp only [sgn, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem ml_rh (μ : Fin n → Row N →₀ ℝ) (s : Fin n) :
    ml n (K.P n i) (Function.update μ s (rh p S c)) =
      ml n (K.P n i) (Function.update μ s (rho' i p S c + (sgn (S i) * c) • Dl i)) := by
  simp only [rh, rho', Fintype.sum_bool, MultilinearMap.map_update_add,
    MultilinearMap.map_update_smul, RingHom.id_apply, smul_eq_mul, ml_xg K hn i]
  simp only [sgn, ite_true, Bool.false_eq_true, ite_false]
  ring

theorem ml_rl_all :
    ml n (K.P n i) (fun _ ↦ rl p S c) = ml n (K.P n i) (fun _ ↦ rlo i p S c + p i • Dl i) :=
  congr_slots _ _ _ fun s μ ↦ ml_rl K hn i μ s

theorem ml_rl_rh (s : Fin n) :
    ml n (K.P n i) (Function.update (fun _ ↦ rl p S c) s (rh p S c)) =
      ml n (K.P n i) (Function.update (fun _ ↦ rlo i p S c + p i • Dl i) s (rho' i p S c)) +
      sgn (S i) * c *
        ml n (K.P n i) (Function.update (fun _ ↦ rlo i p S c + p i • Dl i) s (Dl i)) := by
  have h := congr_slots (ml n (K.P n i)) (Function.update (fun _ ↦ rl p S c) s (rh p S c))
    (Function.update (fun _ ↦ rlo i p S c + p i • Dl i) s
      (rho' i p S c + (sgn (S i) * c) • Dl i)) fun u μ ↦ by
    by_cases hu : u = s
    · subst hu; rw [Function.update_self, Function.update_self]; exact ml_rh K hn i μ u
    · rw [Function.update_of_ne hu, Function.update_of_ne hu]; exact ml_rl K hn i μ u
  rw [h, MultilinearMap.map_update_add, MultilinearMap.map_update_smul]
  rfl

/-- Averaging over the hidden sign of `i` leaves the effect of the bits of `i`. -/
theorem sum_sign :
    ∑ σ, sgn σ * ∑ s, ml n (K.P n i) (Function.update (fun _ ↦ rl p (Function.update S i σ) c) s
        (rh p (Function.update S i σ) c)) =
      2 * c * ∑ s, ml n (K.P n i)
        (Function.update (fun _ ↦ rlo i p S c + p i • Dl i) s (Dl i)) := by
  have h1 : ∀ σ, rlo i p (Function.update S i σ) c = rlo i p S c := fun σ ↦ by
    have := rlo_update (p := p) (S := S) (c := c) i (p i) σ
    rwa [Function.update_eq_self] at this
  have h2 : ∀ σ, rho' i p (Function.update S i σ) c = rho' i p S c := fun σ ↦ by
    have := rho'_update (p := p) (S := S) (c := c) i (p i) σ
    rwa [Function.update_eq_self] at this
  simp only [ml_rl_rh K hn i, h1, h2, Function.update_self, Fintype.sum_bool,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [sgn, ite_true, Bool.false_eq_true, ite_false]
  ring

end

/-- The derivative along a line that is the same in every slot. -/
theorem hasDerivAt_ml (F : (Fin n → Row N) → ℝ) (u v : Row N →₀ ℝ) (t : ℝ) :
    HasDerivAt (fun t : ℝ ↦ ml n F fun _ ↦ u + t • v)
      (∑ s, ml n F (Function.update (fun _ ↦ u + t • v) s v)) t := by
  have h1 : (fun t : ℝ ↦ ml n F fun _ ↦ u + t • v) =
      fun t ↦ ∑ h : Fin n → Row N, (∏ s, (u (h s) + t * v (h s))) * F h := by
    funext t; rw [ml_eq_sum]; rfl
  have h2 : ∀ s, ml n F (Function.update (fun _ ↦ u + t • v) s v) =
      ∑ h : Fin n → Row N, (∏ s' ∈ Finset.univ.erase s, (u (h s') + t * v (h s'))) *
        v (h s) * F h := by
    intro s
    rw [ml_eq_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ s), Function.update_self, mul_comm (v (h s))]
    congr 2
    exact Finset.prod_congr rfl fun s' hs' ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hs')]; rfl
  rw [h1]
  simp only [h2]
  rw [Finset.sum_comm]
  refine HasDerivAt.fun_sum fun h _ ↦ ?_
  have h3 : ∀ s : Fin n, HasDerivAt (fun t : ℝ ↦ u (h s) + t * v (h s)) (v (h s)) t := fun s ↦ by
    simpa using ((hasDerivAt_id t).mul_const (v (h s))).const_add (u (h s))
  have h4 := (HasDerivAt.fun_finsetProd (u := Finset.univ) fun s _ ↦ h3 s).mul_const (F h)
  simp only [smul_eq_mul, Finset.sum_mul] at h4
  exact h4

/-! ## The bound by a random walk -/

theorem sum_sign_sq (n : ℕ) :
    ∑ f : Fin n → Bool, (∑ s, sgn (f s)) ^ 2 = n * 2 ^ n := by
  have h1 : ∀ s t : Fin n, ∑ f : Fin n → Bool, sgn (f s) * sgn (f t) =
      if s = t then 2 ^ n else 0 := by
    intro s t
    split_ifs with h
    · subst h; simp [sgn_sq]
    · have h2 := sum_update s fun f : Fin n → Bool ↦ sgn (f s) * sgn (f t)
      simp only [Function.update_self, Function.update_of_ne (Ne.symm h), Fintype.sum_bool, sgn,
        ite_true, Bool.false_eq_true, ite_false] at h2
      have h3 : ∀ x : ℝ, 1 * x + -1 * x = 0 := fun x ↦ by ring
      simp only [h3, Finset.sum_const_zero, Fintype.card_bool, nsmul_eq_mul, Nat.cast_ofNat] at h2
      simp only [sgn]
      linarith
  simp only [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ s : Fin n, ∑ f : Fin n → Bool, ∑ t, sgn (f s) * sgn (f t) = 2 ^ n := by
    intro s
    rw [Finset.sum_comm]
    simp [h1]
  simp [h2]

theorem abs_sum_rh_le (hp : ∀ g j, xg p S c g j ∈ Set.Icc (0 : ℝ) 1) {Q : (Fin n → Row N) → ℝ}
    {C : ℝ} (hQ : ∀ h, |Q h| ≤ C) :
    |∑ s, ml n Q (Function.update (fun _ ↦ rl p S c) s (rh p S c))| ≤ C * Real.sqrt n := by
  classical
  let q : (Fin n → Bool) → ℝ := fun f ↦ ml n Q fun u ↦ rowlaw (xg p S c (f u))
  have hq : ∀ f, |q f| ≤ C := by
    intro f
    have hpr : ∀ u, IsProb (rowlaw (xg p S c (f u))) := fun u ↦ isProb_rowlaw (hp (f u))
    rw [abs_le]
    constructor
    · rw [← ml_const_prob (-C) hpr]; exact ml_mono (fun h ↦ (abs_le.1 (hQ h)).1) hpr
    · rw [← ml_const_prob C hpr]; exact ml_mono (fun h ↦ (abs_le.1 (hQ h)).2) hpr
  have h1 : ∀ s, ml n Q (Function.update (fun _ ↦ rl p S c) s (rh p S c)) =
      ∑ f : Fin n → Bool, (1 / 2) ^ n * sgn (f s) * q f := by
    intro s
    have e : Function.update (fun _ ↦ rl p S c) s (rh p S c) = fun u ↦
        ∑ g, ((1 / 2) * if u = s then sgn g else 1 : ℝ) • rowlaw (xg p S c g) := by
      funext u
      by_cases hu : u = s
      · subst hu; simp [rh]
      · simp [hu, rl]
    rw [e, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul]
    congr 1
    simp only [RingHom.id_apply]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp
  simp only [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ f : Fin n → Bool, ∑ s, (1 / 2 : ℝ) ^ n * sgn (f s) * q f =
      (1 / 2) ^ n * ((∑ s, sgn (f s)) * q f) := fun f ↦ by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by ring
  simp only [h2]
  rw [← Finset.mul_sum, abs_mul, abs_of_nonneg (by positivity)]
  have hC : 0 ≤ C := (abs_nonneg _).trans (hq fun _ ↦ true)
  have h3 : |∑ f : Fin n → Bool, (∑ s, sgn (f s)) * q f| ≤
      C * ∑ f : Fin n → Bool, |∑ s, sgn (f s)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun f _ ↦ ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hq f) (abs_nonneg _)
  have h4 : ∑ f : Fin n → Bool, |∑ s, sgn (f s)| ≤ 2 ^ n * Real.sqrt n := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h5 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n → Bool)))
      (f := fun f ↦ |∑ s, sgn (f s)|)
    simp only [sq_abs] at h5
    rw [sum_sign_sq] at h5
    refine h5.trans (le_of_eq ?_)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    simp; ring
  calc (1 / 2 : ℝ) ^ n * _ ≤ (1 / 2) ^ n * (C * (2 ^ n * Real.sqrt n)) :=
        mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 hC)) (by positivity)
    _ = ((1 / 2) ^ n * 2 ^ n) * (C * Real.sqrt n) := by ring
    _ = _ := by rw [← mul_pow]; norm_num

end HonestForecasters
