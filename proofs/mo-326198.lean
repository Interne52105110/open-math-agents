import OMAStatements.S_mo_326198
import Mathlib

/-!
Write `φ` for the quotient map from the tensor algebra to the enveloping algebra. The bracket
`⟨x, y⟩ = φ ⁅x, y⁆` equals the commutator `φ x * φ y - φ y * φ x`, because the canonical map from
the Lie algebra to its enveloping algebra is a Lie homomorphism. The left and right actions are
multiplication by `φ t` on the left and on the right. So (i) holds because the commutator of an
element with itself vanishes, (ii) says that both sides equal
`(φ x * φ y - φ y * φ x) * φ t * (φ u * φ v - φ v * φ u)`, and (iii) is the Jacobi identity for
commutators in an associative ring.
-/

open OMA.S_mo_326198 in
theorem OMA.solution : type_of% @OMA.S_mo_326198.main := by
  intro R L _ _ _
  have hb : ∀ x y : L, envelopingBracket R L x y =
      toEnveloping R L (TensorAlgebra.ι R x) * toEnveloping R L (TensorAlgebra.ι R y) -
        toEnveloping R L (TensorAlgebra.ι R y) * toEnveloping R L (TensorAlgebra.ι R x) := by
    intro x y
    have h := @LieHom.map_lie' R L (UniversalEnvelopingAlgebra R L) _ _ _
      LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
      (UniversalEnvelopingAlgebra.ι R) x y
    exact h
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [hb]
    exact sub_self _
  · intro x y u v t
    show envelopingBracket R L x y *
        toEnveloping R L (t * (TensorAlgebra.ι R u * TensorAlgebra.ι R v -
          TensorAlgebra.ι R v * TensorAlgebra.ι R u)) =
      toEnveloping R L ((TensorAlgebra.ι R x * TensorAlgebra.ι R y -
          TensorAlgebra.ι R y * TensorAlgebra.ι R x) * t) * envelopingBracket R L u v
    rw [hb, hb]
    simp only [map_mul, map_sub]
    noncomm_ring
  · intro x y z
    show (envelopingBracket R L x y * toEnveloping R L (TensorAlgebra.ι R z) -
          toEnveloping R L (TensorAlgebra.ι R z) * envelopingBracket R L x y) +
        (envelopingBracket R L y z * toEnveloping R L (TensorAlgebra.ι R x) -
          toEnveloping R L (TensorAlgebra.ι R x) * envelopingBracket R L y z) +
        (envelopingBracket R L z x * toEnveloping R L (TensorAlgebra.ι R y) -
          toEnveloping R L (TensorAlgebra.ι R y) * envelopingBracket R L z x) = 0
    rw [hb, hb, hb]
    noncomm_ring
