import OMAStatements.S_mo_446437
import Mathlib

/-!
Each of the three quintics is reducible over the rationals: it is the product of a quadratic
and a cubic with integer coefficients.  The Galois group of a product embeds in the product of
the Galois groups, and the Galois group of a polynomial of degree at most 3 embeds in the
permutation group of at most three roots, hence in `Perm (Fin 3)`, which is solvable
(its commutator subgroup centralises a 3-cycle, and that centraliser is abelian).
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_446437.main := by
  have k1 : ∀ a b : Equiv.Perm (Fin 3),
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) * (a * b * a⁻¹ * b⁻¹) =
        (a * b * a⁻¹ * b⁻¹) * (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) := by decide +kernel
  have k2 : ∀ a b : Equiv.Perm (Fin 3),
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) * a = a * (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) →
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) * b = b * (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) →
      a * b * a⁻¹ * b⁻¹ = 1 := by decide +kernel
  have h1 : ∀ a ∈ ⁅(⊤ : Subgroup (Equiv.Perm (Fin 3))), (⊤ : Subgroup (Equiv.Perm (Fin 3)))⁆,
      (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) * a = a * (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) := by
    have hle : ⁅(⊤ : Subgroup (Equiv.Perm (Fin 3))), (⊤ : Subgroup (Equiv.Perm (Fin 3)))⁆ ≤
        Subgroup.centralizer {Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2} := by
      refine Subgroup.commutator_le.mpr (fun a _ b _ => ?_)
      rw [Subgroup.mem_centralizer_iff]
      intro h hh
      rw [Set.mem_singleton_iff] at hh
      rw [hh, commutatorElement_def]
      exact k1 a b
    intro a ha
    exact (Subgroup.mem_centralizer_iff.mp (hle ha)) _ (Set.mem_singleton _)
  have hS3 : Group.IsSolvable (Equiv.Perm (Fin 3)) := by
    refine (Group.isSolvable_def _).mpr ⟨2, le_bot_iff.mp ?_⟩
    change ⁅⁅(⊤ : Subgroup (Equiv.Perm (Fin 3))), (⊤ : Subgroup (Equiv.Perm (Fin 3)))⁆, ⁅(⊤ : Subgroup (Equiv.Perm (Fin 3))), (⊤ : Subgroup (Equiv.Perm (Fin 3)))⁆⁆ ≤ (⊥ : Subgroup (Equiv.Perm (Fin 3)))
    refine Subgroup.commutator_le.mpr (fun a ha b hb => ?_)
    rw [commutatorElement_def]
    exact Subgroup.mem_bot.mpr (k2 a b (h1 a ha) (h1 b hb))
  have key : ∀ q : ℚ[X], q.natDegree ≤ 3 → Group.IsSolvable q.Gal := by
    intro q hq
    classical
    have hF : Fact ((q.map (algebraMap ℚ q.SplittingField)).Splits) :=
      ⟨SplittingField.splits q⟩
    have hcard : Fintype.card (q.rootSet q.SplittingField) ≤ Fintype.card (Fin 3) := by
      have h := ncard_rootSet_le q q.SplittingField
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h
      rw [Fintype.card_fin]
      exact h.trans hq
    obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le hcard
    have hP : Group.IsSolvable (Equiv.Perm (q.rootSet q.SplittingField)) :=
      Group.isSolvable_of_isSolvable_injective (Equiv.Perm.viaEmbeddingHom_injective ι)
    exact Group.isSolvable_of_isSolvable_injective (Gal.galActionHom_injective q q.SplittingField)
  refine ⟨?_, ?_, ?_⟩
  · have e : ((X ^ 2 + 20) ^ 2 * (X - 5) - (-(640320 ^ 3) - 1728) : ℚ[X]) =
        (X ^ 2 + 1881 * X + 9280874) * (X ^ 3 - 1886 * X ^ 2 - 5733268 * X + 28288005272) := by
      ring
    rw [e]
    exact gal_mul_isSolvable (key _ (by compute_degree; norm_num)) (key _ (by compute_degree))
  · have e : (X * (X - 5) ^ 4 - 396 ^ 4 : ℚ[X]) =
        (X ^ 2 - 82 * X + 14641) * (X ^ 3 + 62 * X ^ 2 - 9407 * X - 1679616) := by
      ring
    rw [e]
    exact gal_mul_isSolvable (key _ (by compute_degree; norm_num)) (key _ (by compute_degree))
  · have e : (X ^ 3 * (X - 5) ^ 2 - (-(300 ^ 3)) : ℚ[X]) =
        (X ^ 2 + 15 * X + 900) * (X ^ 3 - 25 * X ^ 2 - 500 * X + 30000) := by
      ring
    rw [e]
    exact gal_mul_isSolvable (key _ (by compute_degree; norm_num)) (key _ (by compute_degree))
