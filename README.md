# The algebra tactic

This repository contains the source code of the `algebra` and `polynomial` tactic suite, as described in the ITP 2026 paper "A Lean Tactic for Normalizing Expressions in an Algebra over a Ring."

## How to run this project

* Install Lean 4 following the instructions at https://lean-lang.org/install/
* Get the Mathlib cache by running `lake exe cache get`.
* Open your editor.

## Contents

The core normalization algorithm is defined in `AlgebraTactic/Algebra/Basic`

Additional tactics for polynomial-like types are defined in `AlgebraTactic/Polynomial/Basic`

A number of example proofs are documented in `Examples.lean` and the `Test` folder. 

The files in the ForMathlib folder existed in Mathlib prior to this work, but were generalized for use by the `algebra` tactic. These changes have been merged into Mathlib, but we maintain the files here to document the changes made.