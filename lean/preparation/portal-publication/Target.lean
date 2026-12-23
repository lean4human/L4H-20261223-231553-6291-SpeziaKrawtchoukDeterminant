import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Choose.Basic

def speziaMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j =>
  ∑ k ∈ Finset.range (min i.val j.val + 1),
    (-1 : ℤ) ^ k * (Nat.choose j.val k : ℤ) *
      (Nat.choose (n - 1 - j.val) (i.val - k) : ℤ)

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, (speziaMatrix n).det = (-2 : ℤ) ^ (n * (n - 1) / 2)
