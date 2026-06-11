/-
Copyright (c) 2026 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arend Mellendijk
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import AlgebraTactic.Polynomial.Basic

/-! # The `polynomial Tactic -/

axiom sorryPolynomialTest {P : Prop} : P
section poly
open _root_.Polynomial

example (a : ℚ) : (X + C a)^2 = X^2 + C (2*a) * X +  C (a^2) := by
  polynomial

example (a : ℚ) : (X + C a)^2 = X^2 + (2*a) • X +  C (a^2) := by
  polynomial

example (a : ℚ) : (2*X + C a)^2 = 4 * monomial 2 1 + monomial 1 (4*a) + monomial 0 (a^2) := by
  polynomial

example (a : ℚ) : (X - C a)*(X + C a) = X^2 - C (a^2) := by
  polynomial

example {P : ℚ[X] → Prop} (h : P (X ^ 2 + X + C 4⁻¹)) : P ((X + C 2⁻¹) ^ 2) := by
  polynomial_nf at h ⊢
  exact h

example (a : ℚ) : (C a * X + C 4)^2 = 0 := by
  polynomial_nf
  guard_target = C 16 + C (a * 8) * X + C (a ^ 2) * X ^ 2 = 0
  apply sorryPolynomialTest

example (a b c : ℚ) : (X + C a)^2 = X^2 + C c * X + C b := by
  match_coefficients
  · guard_target = a^2 = b
    apply sorryPolynomialTest
  · guard_target = a * 2 = c
    apply sorryPolynomialTest

example (a : ℚ) : (X * C (C a) - C X) * (X * C (C a) + C X) = X^2 * (C <| C (a^2)) - C (X^2):= by
  match_coefficients
  · algebra

example (a b c : ℚ) : (X + C a)^2 = X^2 + C c * X + C b := by
  polynomial_nf
  guard_target = C (a ^ 2) + C (a * 2) * X + X ^ 2 = C b + C c * X + X ^ 2
  apply sorryPolynomialTest


example (a : ℚ) (n : ℕ) : (X^n + C a)^2 = 0 := by
  polynomial_nf
  guard_target = C (a ^ 2) + C (a * 2) * X ^ n + X ^ (n * 2) = 0
  apply sorryPolynomialTest

example (a b c d e : ℚ) (n : ℕ) : (X^n + C a)*(X^n + X * C a) =
    X^(2*n) + X^(n+1) * C b + X^n * C c + C d * X + C e := by
  match_coefficients
  · guard_target = e = 0
    apply sorryPolynomialTest
  · guard_target = a^2 = d
    apply sorryPolynomialTest
  · guard_target = a = b
    apply sorryPolynomialTest
  · guard_target = a = c
    apply sorryPolynomialTest

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {r₁ r₂ r₃ : R} {a₁ a₂ a₃ : A}
example : Polynomial.map (algebraMap R A) (C r₁ * X) = C a₁ * X := by
  polynomial_nf
  -- simp_rw [Polynomial.map_C]
  match_coefficients
  apply sorryPolynomialTest

end poly

section mvpoly
open _root_.MvPolynomial

example (a : ℚ) : (X 0 + C a)^2 = X 0^2 + C (2*a) * X 0 +  C (a^2) := by
  polynomial

example (a : ℚ) : (X 0 + C a)^2 = X 0^2 + (2*a) • X 0 +  C (a^2) := by
  polynomial

example (a : ℚ) : (X 0 - C a)*(X 0 + C a) = (X 0)^2 - C (a^2) := by
  polynomial

example (a : ℚ) : (X 0 - X 1 * C a)*(X 0 + X 1 * C a) = (X 0)^2 - (X 1) ^ 2 * C (a^2) := by
  polynomial

example (a : ℚ) : ((X 0 + C a)^2).eval (fun _ ↦ -a) = 0 := by
  polynomial_nf
  guard_target = (eval fun i => -a) (C (a ^ 2) + C (a * 2) * X 0 + X 0 ^ 2) = 0
  apply sorryPolynomialTest

example (a b c : ℤ) : (X 0 * C a + X 1 * X 37 * C (b*(c-1)))^2 * (X 0 - 1) = 0 := by
  polynomial_nf
  guard_target = C (a * b * 2 - a * b * c * 2) * (X 0 * X 1 * X 37) +
            C (b ^ 2 - b ^ 2 * c * 2 + b ^ 2 * c ^ 2) * (X 0 * X 1 ^ 2 * X 37 ^ 2) +
          C (-a ^ 2) * X 0 ^ 2 +
        C (-(a * b * 2) + a * b * c * 2) * (X 0 ^ 2 * X 1 * X 37) +
      C (a ^ 2) * X 0 ^ 3 +
    C (-b ^ 2 + (b ^ 2 * c * 2 - b ^ 2 * c ^ 2)) * (X 1 ^ 2 * X 37 ^ 2) = 0
  apply sorryPolynomialTest


end mvpoly
