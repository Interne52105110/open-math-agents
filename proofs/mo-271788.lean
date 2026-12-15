import OMAStatements.S_mo_271788
import Mathlib

/-!
Split the sum on its last bit and induct on the dimension.
The splitting equivalence handles the cut term.
-/

open OMA.S_mo_271788 in
theorem OMA.solution : type_of% @OMA.S_mo_271788.main := by
  have splitSig : ∀ (S : HigherSignatureSystem) (k : ℕ) (M : S.Manifold)
      (f : S.RefMap (k+1) M) (x : TorusCohom (k+1)),
      S.higherSig M f x = S.higherSig M (S.proj f) (evenPart x) +
        S.higherSig (S.cutManifold f) (S.cutMap f) (oddPart x) := by
    intro S k M f x
    simp only [HigherSignatureSystem.higherSig, sumOverSubsets, evenPart, oddPart,
      S.basis_even_proj, S.basis_odd_cut]
  refine ⟨splitSig, ?_, ?_⟩
  · intro S k
    induction k with
    | zero =>
      intro M f x y c
      simp [HigherSignatureSystem.higherSig, sumOverSubsets, add_mul, mul_assoc]
    | succ k ih =>
      intro M f x y c
      have a := ih M (S.proj f) (evenPart x) (evenPart y) c
      have b := ih _ (S.cutMap f) (oddPart x) (oddPart y) c
      constructor
      · refine (splitSig S k M f (fun I => x I + y I)).trans ?_
        rw [splitSig S k M f x, splitSig S k M f y]
        exact (congrArg₂ (· + ·) a.1 b.1).trans (add_add_add_comm _ _ _ _)
      · refine (splitSig S k M f (fun I => c * x I)).trans ?_
        rw [splitSig S k M f x]
        exact (congrArg₂ (· + ·) a.2 b.2).trans (mul_add _ _ _).symm
  · intro S k
    induction k with
    | zero =>
      intro M M' h f x
      simp only [HigherSignatureSystem.higherSig, sumOverSubsets, S.basis_zero_eq_signature,
        S.signature_homotopy_invariant h]
    | succ k ih =>
      intro M M' h f x
      obtain ⟨hN, eq⟩ := S.codim1_splitting h f
      rw [splitSig, splitSig S k M, S.proj_naturality, eq, ih _ _ h, ih _ _ hN]
