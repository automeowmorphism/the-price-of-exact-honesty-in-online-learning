module

public import Honest.Defs

/-!
# Averages of translations

Finite signed averages of translations of loss vectors form the group algebra of `ℝ^N`. It is a
commutative ring and acts on functions of the loss vector.
-/

@[expose] public section

noncomputable section

namespace HonestForecasters

variable {N : ℕ}

/-- Finite signed averages of translations. -/
abbrev Op (N : ℕ) := AddMonoidAlgebra ℝ (Fin N → ℝ)

/-- Translations act on functions. -/
def shiftHom (N : ℕ) : Multiplicative (Fin N → ℝ) →* Module.End ℝ ((Fin N → ℝ) → ℝ) where
  toFun u := { toFun := fun f z ↦ f (z + u.toAdd), map_add' := fun _ _ ↦ rfl,
               map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext f z; simp
  map_mul' u v := by ext f z; simp [add_assoc]

/-- The action of an operator on a function. -/
def act : Op N →ₐ[ℝ] Module.End ℝ ((Fin N → ℝ) → ℝ) := AddMonoidAlgebra.lift ℝ _ _ (shiftHom N)

/-- Translation by `u` with weight `c`. -/
abbrev sh (u : Fin N → ℝ) (c : ℝ) : Op N := AddMonoidAlgebra.single u c

@[simp] theorem act_sh (u : Fin N → ℝ) (c : ℝ) (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    act (sh u c) f z = c * f (z + u) := by
  simp [act, sh, AddMonoidAlgebra.lift_single, shiftHom]

theorem act_mul (S R : Op N) (f : (Fin N → ℝ) → ℝ) : act (S * R) f = act S (act R f) := by
  rw [map_mul]; rfl

theorem act_mul_comm (S R : Op N) (f : (Fin N → ℝ) → ℝ) : act S (act R f) = act R (act S f) := by
  rw [← act_mul, mul_comm, act_mul]

/-- `d` times the `j`-th basis vector. -/
abbrev bv (j : Fin N) (d : ℝ) : Fin N → ℝ := Pi.single j d

/-- The losses `x` without those of the experts `i` and `a`. -/
def rest (i a : Fin N) (x : Fin N → ℝ) : Fin N → ℝ :=
  fun j ↦ if j = i ∨ j = a then 0 else x j

/-- The average over the random estimate of the loss vector `x` that is made for expert `i`
with reserve `a`: with probability `1/3` each, only the loss of `i`, only that of `a`, or only
those of the others are estimated. -/
def est (i a : Fin N) (x : Fin N → ℝ) : Op N :=
  sh 0 ((1 - x i) / 3) + sh (bv i 3) (x i / 3) + sh 0 ((1 - x a) / 3) + sh (bv a 3) (x a / 3) +
    sh ((3 : ℝ) • rest i a x) (1 / 3)

theorem act_est (i a : Fin N) (x : Fin N → ℝ) (f : (Fin N → ℝ) → ℝ) (z : Fin N → ℝ) :
    act (est i a x) f z = (1 - x i) / 3 * f z + x i / 3 * f (z + bv i 3) +
      (1 - x a) / 3 * f z + x a / 3 * f (z + bv a 3) +
      1 / 3 * f (z + (3 : ℝ) • rest i a x) := by
  simp only [est, map_add, LinearMap.add_apply, Pi.add_apply, act_sh, add_zero]

/-- Changing the loss of `i` or `a` changes the estimate linearly. -/
theorem est_update {i a j : Fin N} (hj : j = i ∨ j = a) (hia : i ≠ a) (x : Fin N → ℝ) (y : ℝ) :
    est i a (Function.update x j y) =
      est i a x + (y - x j) • (sh (bv j 3) (1 / 3) - sh 0 (1 / 3)) := by
  have hr : rest i a (Function.update x j y) = rest i a x := by
    funext u
    simp only [rest]
    split_ifs with h
    · rfl
    · rw [Function.update_of_ne]
      rintro rfl; exact h hj
  have key : ∀ (u : Fin N → ℝ) (c d : ℝ), sh u (c + d) = sh u c + sh u d :=
    fun u c d ↦ AddMonoidAlgebra.single_add u c d
  have key2 : ∀ (u : Fin N → ℝ) (c d : ℝ), c • sh u d = sh u (c * d) :=
    fun u c d ↦ AddMonoidAlgebra.smul_single' c u d
  rw [smul_sub, key2, key2]
  simp only [est, hr]
  rcases hj with rfl | rfl
  · rw [Function.update_self, Function.update_of_ne hia.symm,
      show y / 3 = x j / 3 + (y - x j) * (1 / 3) by ring, key,
      show (1 - x j) / 3 = (1 - y) / 3 + (y - x j) * (1 / 3) by ring, key]
    abel
  · rw [Function.update_self, Function.update_of_ne hia,
      show y / 3 = x j / 3 + (y - x j) * (1 / 3) by ring, key,
      show (1 - x j) / 3 = (1 - y) / 3 + (y - x j) * (1 / 3) by ring, key]
    abel

end HonestForecasters
