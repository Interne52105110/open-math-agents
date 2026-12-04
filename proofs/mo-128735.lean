import OMAStatements.S_mo_128735
import Mathlib

/-!
Write `X, Y, Z` for the images of the generators and `R1, R2, R3` for the images of the three
relations, which vanish in the quotient. For each generator `V` the commutator `G * V - V * G` of
the image `G` of `g` is an explicit combination of products `m * Ri * m'` with coefficients that
are cubic monomials in `a, b, c` (eleven to fourteen products for each generator). Each such
identity holds in every `k`-algebra: after expanding the products both sides are linear
combinations of words of length four with equal coefficients. Hence `G` commutes with `X`, `Y` and
`Z`. The elements commuting with `G` contain the scalars and are closed under sums and products,
and the quotient map is onto, so `G` is central.
-/

set_option maxHeartbeats 4000000 in
open OMA.S_mo_128735 in
theorem OMA.solution : type_of% @OMA.S_mo_128735.main := by
  intro k _ a b c
  have key : ∀ X Y Z : SklyaninAlgebra k a b c,
      c • (X * X) + b • (Z * Y) + a • (Y * Z) = 0 →
      a • (Z * X) + c • (Y * Y) + b • (X * Z) = 0 →
      b • (Y * X) + a • (X * Y) + c • (Z * Z) = 0 →
      X * ((c * (c ^ 3 - b ^ 3)) • (Y * Y * Y) + (b * (c ^ 3 - a ^ 3)) • (Y * X * Z)
        + (a * (b ^ 3 - c ^ 3)) • (X * Y * Z) + (c * (a ^ 3 - c ^ 3)) • (X * X * X)) = ((c * (c ^ 3 - b ^ 3)) • (Y * Y * Y) + (b * (c ^ 3 - a ^ 3)) • (Y * X * Z)
        + (a * (b ^ 3 - c ^ 3)) • (X * Y * Z) + (c * (a ^ 3 - c ^ 3)) • (X * X * X)) * X ∧
      Y * ((c * (c ^ 3 - b ^ 3)) • (Y * Y * Y) + (b * (c ^ 3 - a ^ 3)) • (Y * X * Z)
        + (a * (b ^ 3 - c ^ 3)) • (X * Y * Z) + (c * (a ^ 3 - c ^ 3)) • (X * X * X)) = ((c * (c ^ 3 - b ^ 3)) • (Y * Y * Y) + (b * (c ^ 3 - a ^ 3)) • (Y * X * Z)
        + (a * (b ^ 3 - c ^ 3)) • (X * Y * Z) + (c * (a ^ 3 - c ^ 3)) • (X * X * X)) * Y ∧
      Z * ((c * (c ^ 3 - b ^ 3)) • (Y * Y * Y) + (b * (c ^ 3 - a ^ 3)) • (Y * X * Z)
        + (a * (b ^ 3 - c ^ 3)) • (X * Y * Z) + (c * (a ^ 3 - c ^ 3)) • (X * X * X)) = ((c * (c ^ 3 - b ^ 3)) • (Y * Y * Y) + (b * (c ^ 3 - a ^ 3)) • (Y * X * Z)
        + (a * (b ^ 3 - c ^ 3)) • (X * Y * Z) + (c * (a ^ 3 - c ^ 3)) • (X * X * X)) * Z := by
    intro X Y Z h1 h2 h3
    have kx : ((c * (c ^ 3 - b ^ 3)) • (Y * Y * Y) + (b * (c ^ 3 - a ^ 3)) • (Y * X * Z)
        + (a * (b ^ 3 - c ^ 3)) • (X * Y * Z) + (c * (a ^ 3 - c ^ 3)) • (X * X * X)) * X - X * ((c * (c ^ 3 - b ^ 3)) • (Y * Y * Y) + (b * (c ^ 3 - a ^ 3)) • (Y * X * Z)
        + (a * (b ^ 3 - c ^ 3)) • (X * Y * Z) + (c * (a ^ 3 - c ^ 3)) • (X * X * X)) =
          (a * c * c) • ((c • (X * X) + b • (Z * Y) + a • (Y * Z)) * Y * Z)
          + (-(a * c * c)) • (Y * Z * (c • (X * X) + b • (Z * Y) + a • (Y * Z)))
          + (b * b * c) • ((a • (Z * X) + c • (Y * Y) + b • (X * Z)) * Z * Z)
          + (c * c * c) • (Y * (a • (Z * X) + c • (Y * Y) + b • (X * Z)) * X)
          + (-(a * b * c)) • (Z * (a • (Z * X) + c • (Y * Y) + b • (X * Z)) * Z)
          + (-(c * c * c) + b * b * b) • (X * Y * (a • (Z * X) + c • (Y * Y) + b • (X * Z)))
          + (-(a * a * b)) • (Y * X * (a • (Z * X) + c • (Y * Y) + b • (X * Z)))
          + (a * a * b) • ((b • (Y * X) + a • (X * Y) + c • (Z * Z)) * X * Z)
          + (-(b * b * b)) • (X * (b • (Y * X) + a • (X * Y) + c • (Z * Z)) * Z)
          + (a * b * c) • (Y * (b • (Y * X) + a • (X * Y) + c • (Z * Z)) * Y)
          + (-(b * b * c)) • (Y * Y * (b • (Y * X) + a • (X * Y) + c • (Z * Z))) := by
      simp only [mul_add, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
      module
    have ky : ((c * (c ^ 3 - b ^ 3)) • (Y * Y * Y) + (b * (c ^ 3 - a ^ 3)) • (Y * X * Z)
        + (a * (b ^ 3 - c ^ 3)) • (X * Y * Z) + (c * (a ^ 3 - c ^ 3)) • (X * X * X)) * Y - Y * ((c * (c ^ 3 - b ^ 3)) • (Y * Y * Y) + (b * (c ^ 3 - a ^ 3)) • (Y * X * Z)
        + (a * (b ^ 3 - c ^ 3)) • (X * Y * Z) + (c * (a ^ 3 - c ^ 3)) • (X * X * X)) =
          (-(a * a * c)) • ((c • (X * X) + b • (Z * Y) + a • (Y * Z)) * Z * Z)
          + (-(c * c * c)) • (X * (c • (X * X) + b • (Z * Y) + a • (Y * Z)) * Y)
          + (a * b * c) • (Z * (c • (X * X) + b • (Z * Y) + a • (Y * Z)) * Z)
          + (a * b * b) • (X * Y * (c • (X * X) + b • (Z * Y) + a • (Y * Z)))
          + (c * c * c + -(a * a * a)) • (Y * X * (c • (X * X) + b • (Z * Y) + a • (Y * Z)))
          + (-(b * c * c)) • ((a • (Z * X) + c • (Y * Y) + b • (X * Z)) * X * Z)
          + (b * c * c) • (X * Z * (a • (Z * X) + c • (Y * Y) + b • (X * Z)))
          + (-(a * b * b)) • ((b • (Y * X) + a • (X * Y) + c • (Z * Z)) * Y * Z)
          + (-(a * b * c)) • (X * (b • (Y * X) + a • (X * Y) + c • (Z * Z)) * X)
          + (a * a * a) • (Y * (b • (Y * X) + a • (X * Y) + c • (Z * Z)) * Z)
          + (a * a * c) • (X * X * (b • (Y * X) + a • (X * Y) + c • (Z * Z))) := by
      simp only [mul_add, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
      module
    have kz : ((c * (c ^ 3 - b ^ 3)) • (Y * Y * Y) + (b * (c ^ 3 - a ^ 3)) • (Y * X * Z)
        + (a * (b ^ 3 - c ^ 3)) • (X * Y * Z) + (c * (a ^ 3 - c ^ 3)) • (X * X * X)) * Z - Z * ((c * (c ^ 3 - b ^ 3)) • (Y * Y * Y) + (b * (c ^ 3 - a ^ 3)) • (Y * X * Z)
        + (a * (b ^ 3 - c ^ 3)) • (X * Y * Z) + (c * (a ^ 3 - c ^ 3)) • (X * X * X)) =
          (-(c * c * c) + a * a * a) • ((c • (X * X) + b • (Z * Y) + a • (Y * Z)) * X * Z)
          + (b * b * c) • ((c • (X * X) + b • (Z * Y) + a • (Y * Z)) * Y * Y)
          + (b * b * b) • (X * (c • (X * X) + b • (Z * Y) + a • (Y * Z)) * Z)
          + (-(a * b * c)) • (Y * (c • (X * X) + b • (Z * Y) + a • (Y * Z)) * Y)
          + (a * a * c) • (Y * Y * (c • (X * X) + b • (Z * Y) + a • (Y * Z)))
          + (c * c * c) • (Z * X * (c • (X * X) + b • (Z * Y) + a • (Y * Z)))
          + (-(a * a * c)) • ((a • (Z * X) + c • (Y * Y) + b • (X * Z)) * X * X)
          + (-(b * b * b)) • ((a • (Z * X) + c • (Y * Y) + b • (X * Z)) * Y * Z)
          + (a * b * c) • (X * (a • (Z * X) + c • (Y * Y) + b • (X * Z)) * X)
          + (c * c * c + -(a * a * a)) • (Y * (a • (Z * X) + c • (Y * Y) + b • (X * Z)) * Z)
          + (-(c * c * c)) • (Z * (a • (Z * X) + c • (Y * Y) + b • (X * Z)) * Y)
          + (-(b * b * c)) • (X * X * (a • (Z * X) + c • (Y * Y) + b • (X * Z)))
          + (a * c * c) • ((b • (Y * X) + a • (X * Y) + c • (Z * Z)) * X * Y)
          + (-(a * c * c)) • (X * Y * (b • (Y * X) + a • (X * Y) + c • (Z * Z))) := by
      simp only [mul_add, add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc]
      module
    rw [h1, h2, h3] at kx ky kz
    simp only [mul_zero, zero_mul, smul_zero, add_zero] at kx ky kz
    exact ⟨(sub_eq_zero.mp kx).symm, (sub_eq_zero.mp ky).symm, (sub_eq_zero.mp kz).symm⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : FreeAlgebra k (Fin 3) →ₐ[k] SklyaninAlgebra k a b c,
      φ = RingQuot.mkAlgHom k (OMA.S_mo_128735.Rel k a b c) := ⟨_, rfl⟩
  have hs : Function.Surjective φ := by
    rw [hφ]
    exact RingQuot.mkAlgHom_surjective k _
  have e1 : φ (r1 k a b c) = 0 := by
    rw [hφ, RingQuot.mkAlgHom_rel k OMA.S_mo_128735.Rel.rel1, map_zero]
  have e2 : φ (r2 k a b c) = 0 := by
    rw [hφ, RingQuot.mkAlgHom_rel k OMA.S_mo_128735.Rel.rel2, map_zero]
  have e3 : φ (r3 k a b c) = 0 := by
    rw [hφ, RingQuot.mkAlgHom_rel k OMA.S_mo_128735.Rel.rel3, map_zero]
  simp only [r1, map_add, map_smul, map_mul] at e1
  simp only [r2, map_add, map_smul, map_mul] at e2
  simp only [r3, map_add, map_smul, map_mul] at e3
  obtain ⟨hx, hy, hz⟩ := key (φ (x k)) (φ (y k)) (φ (z k)) e1 e2 e3
  have hg : φ (g k a b c) =
      ((c * (c ^ 3 - b ^ 3)) • (φ (y k) * φ (y k) * φ (y k)) + (b * (c ^ 3 - a ^ 3)) • (φ (y k) * φ (x k) * φ (z k))
        + (a * (b ^ 3 - c ^ 3)) • (φ (x k) * φ (y k) * φ (z k)) + (c * (a ^ 3 - c ^ 3)) • (φ (x k) * φ (x k) * φ (x k))) := by
    simp only [g, map_add, map_smul, map_mul]
  have comm : ∀ W : SklyaninAlgebra k a b c, φ (x k) * W = W * φ (x k) →
      φ (y k) * W = W * φ (y k) → φ (z k) * W = W * φ (z k) →
      ∀ f : FreeAlgebra k (Fin 3), φ f * W = W * φ f := by
    intro W wx wy wz f
    induction f using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes]
      exact Algebra.commutes r W
    | grade1 i =>
      fin_cases i
      · exact wx
      · exact wy
      · exact wz
    | mul p q hp hq =>
      rw [map_mul, mul_assoc, hq, ← mul_assoc (φ p) W (φ q), hp, mul_assoc]
    | add p q hp hq =>
      rw [map_add, add_mul, mul_add, hp, hq]
  rw [← hφ, Subalgebra.mem_center_iff]
  intro w
  obtain ⟨f, rfl⟩ := hs w
  rw [hg]
  exact comm _ hx hy hz f
