/-
Copyright (c) 2026 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arend Mellendijk
-/
import AlgebraTactic.Algebra.Basic
import AlgebraTactic.Polynomial.Basic

/-!

# Examples of the Algebra Tactic Suite.

-/


/-- `algebra` supports variable exponents in both the base ring and the main ring.
It also supports rational constants in the base ring when the main ring is not a field. -/
example {R A : Type*} [Field R] [CharZero R] [CommRing A] [Algebra R A] (n : ℕ) (r : R) (a : A) :
  (1 + (1/2 * r ^ n) • a)^2 = 1 + (r^n) • a + (1/4 * r^(2*n)) • a^2 := by
  algebra

/-- `algebra_nf` groups coefficients in the base ring by the atom they multiply -/
example {R A : Type*} {a b : R} [CommSemiring R]
    [CommSemiring A] [Algebra R A] (x y : A) :
    ((a + b) • (x + y))^2 = 0 := by
  algebra_nf with R
  guard_target =
    (a * b * 4 + a ^ 2 * 2 + b ^ 2 * 2) • (x * y) +
    (a * b * 2 + a ^ 2 + b ^ 2) • x ^ 2 +
    (a * b * 2 + a ^ 2 + b ^ 2) • y ^ 2 = 0
  sorry

/-- algebra_nf normalizes in all subexpressions. -/
example {R A : Type*} [Field R] [CharZero R] [CommSemiring A] [Algebra R A]
    {P : A → Prop} {a : A} (h : P 0) :
    P (((2/3 : R) • a)^2 + (-4/9 : R) • a^2) := by
  algebra_nf with R
  exact h

example {A : Type*} [CommRing A] [Algebra ℚ A] (x y : A) :
    (1/2 : ℚ) • (x + y) = (1/2 : ℚ) • x + (1/2 : ℚ) • y := by
  algebra

/- When the base ring is ambiguous, the user can pass the intended ring explicitly -/
example {A R R' : Type*} [CommRing A] [CommRing R] [CommRing R'] [Algebra R A] [Algebra R' A]
    (r : R) (r' : R') (x : A) :
    (r : R) • x + (1 : R) • x + (r' : R') • x = (r + 1 : R) • x + (r' : R') • x := by
  algebra with R

example {a b : ℤ} (x y : ℚ) (ha : a = 2) :
    (a + b) • (x + y*x) = b • x + (2:ℤ) • (x + x*y) + b • x*y := by
  match_scalars_alg with ℤ
  · guard_target = a + b = 2 + b
    grind
  · grind

example (a b c : ℤ) (x : ℚ) : (1 + a • x)^2 = 1 + c • x + b • (x ^ 2) := by
  match_scalars_alg with ℤ
  · guard_target = a*2 = c
    sorry
  · guard_target = a^2 = b
    sorry

open Polynomial

example : C (2/3 : ℚ) + C (1/3) = 1 := by
  polynomial

example (a : ℚ) : (C a * X + C 4)^2 = 0 := by
  polynomial_nf
  guard_target = C 16 + C (a * 8) * X + C (a ^ 2) * X ^ 2 = 0
  sorry

example (a : ℚ) (n : ℕ) : (C a * X ^ n + C (1/3))^2 = 0 := by
  polynomial_nf
  guard_target = C (1 / 9) + C (a * (2 / 3)) * X ^ n + C (a ^ 2) * X ^ (n * 2) = 0
  sorry

example (a b c : ℚ) : (X + C a)^2 = X^2 + C c * X + C b := by
  match_coefficients
  · guard_target = a^2 = b
    sorry
  · guard_target = a*2 = c
    sorry

/-!

# Performance

We measure roughly a 50% slowdown in the normalization of large terms by `algebra` in place of `ring`.

Comment out the exit command to run these tests.
-/

#exit

/-- info: Used 516 heartbeats, which is less than the current maximum of 200000. -/
#count_heartbeats in
example {R : Type*} [CommSemiring R] (x y : R) : 1 + (x + y) ^ 10 = (y + x) ^ 10 + 1 := by
  ring

/-- info: Used 738 heartbeats, which is less than the current maximum of 200000. -/
#count_heartbeats in
example {R : Type*} [CommSemiring R] (x y : R) : 1 + (x + y) ^ 10 = (y + x) ^ 10 + 1 := by
  algebra

/- 43% increase -/

/-- info: Used 1004 heartbeats, which is less than the current maximum of 200000. -/
#count_heartbeats in
example {R : Type*} [CommSemiring R] (x y : R) : 1 + (x + y) ^ 20 = (y + x) ^ 20 + 1 := by
  ring

/-- info: Used 1513 heartbeats, which is less than the current maximum of 200000. -/
#count_heartbeats in
example {R : Type*} [CommSemiring R] (x y : R) : 1 + (x + y) ^ 20 = (y + x) ^ 20 + 1 := by
  algebra

/- 51% increase -/

/-- info: Used 2881 heartbeats, which is less than the current maximum of 200000. -/
#count_heartbeats in
example {R : Type*} [CommSemiring R] (x y : R) : 1 + (x + y) ^ 40 = (y + x) ^ 40 + 1 := by
  ring

/-- info: Used 4383 heartbeats, which is less than the current maximum of 200000. -/
#count_heartbeats in
example {R : Type*} [CommSemiring R] (x y : R) : 1 + (x + y) ^ 40 = (y + x) ^ 40 + 1 := by
  algebra

/- 52% increase -/
