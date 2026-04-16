import Mathlib

/-!
# Napoleon's Theorem
This file contains a formalization of Napoleon's Theorem using complex coordinates.
It states that the centers of equilateral triangles constructed on the sides
of any triangle form an equilateral triangle.
-/
/-- `omega` represents the complex number `1/2 + i√3/2`, which corresponds to a 60-degree rotation.
-/
noncomputable def omega : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

/-- The minimal polynomial equation satisfied by `omega`, representing `omega^2 - omega + 1 = 0`. -/
lemma omega_sq_sub_omega_add_one : omega ^ 2 - omega + 1 = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  unfold omega
  apply Complex.ext
  · simp only [sq, Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.one_re,
               Complex.zero_re]
    nlinarith
  · simp only [sq, Complex.mul_im, Complex.sub_im, Complex.add_im,
               Complex.one_im, Complex.zero_im]
    ring

/-- Algebraic characterization of an equilateral triangle in the complex plane. -/
def IsEquilateral (z1 z2 z3 : ℂ) : Prop :=
  (z1 - z2) ^ 2 + (z2 - z3) ^ 2 + (z3 - z1) ^ 2 = 0
variable (A B C : ℂ)

noncomputable def D : ℂ := omega * B + (1 - omega) * C

noncomputable def E : ℂ := omega * C + (1 - omega) * A

noncomputable def F : ℂ := omega * A + (1 - omega) * B


noncomputable def centroid (z1 z2 z3 : ℂ) : ℂ := (z1 + z2 + z3) / 3

noncomputable def X : ℂ := centroid B C (D B C)
noncomputable def Y : ℂ := centroid C A (E A C)
noncomputable def Z : ℂ := centroid A B (F A B)

@[simp]
lemma X_eq : X B C = ((1 + omega) * B + (2 - omega) * C) / 3 := by
  unfold X centroid D
  ring

@[simp]
lemma Y_eq : Y A C = ((2 - omega) * A + (1 + omega) * C) / 3 := by
  unfold Y centroid E
  ring

@[simp]
lemma Z_eq : Z A B = ((1 + omega) * A + (2 - omega) * B) / 3 := by
  unfold Z centroid F
  ring

/-- **Napoleon's Theorem**: The centroids of the equilateral triangles
constructed on the sides of any triangle themselves form an equilateral triangle. -/
theorem napoleon : IsEquilateral (X B C) (Y A C) (Z A B) := by
  unfold IsEquilateral
  simp only [X_eq, Y_eq, Z_eq]
  linear_combination (2 / 3 * (A ^ 2 + B ^ 2 + C ^ 2 - A * B - B * C - C * A)) *
    omega_sq_sub_omega_add_one
