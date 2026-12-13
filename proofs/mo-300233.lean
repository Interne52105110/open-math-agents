import OMAStatements.S_mo_300233
import Mathlib

/-!
At p = 2 the element (2x - 1)/3 is an involution generating the quadratic algebra.
The induced map from the group algebra is surjective between two-dimensional spaces.
-/

open Polynomial OMA.S_mo_300233 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_300233.main) := by
  intro h
  apply (h 2 Nat.prime_two).false
  unfold H0
  rw [show ((2 : ℕ) : ℂ) - 1 = 1 by norm_num, map_one, one_mul,
    show C ((2 : ℕ) : ℂ) = (2 : ℂ[X]) by rw [map_natCast]; norm_num]
  let f : ℂ[X] := X ^ 2 - X - 2
  let x := AdjoinRoot.root f
  have hx : x ^ 2 - x - 2 = 0 := by
    have he : aeval x f = 0 := by
      unfold x
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    simpa only [f, map_sub, map_pow, aeval_X, map_ofNat] using he
  let c := algebraMap ℂ (AdjoinRoot f) (1 / 3)
  have hc : 3 * c = 1 := by
    simpa only [map_mul, map_one, map_ofNat] using congrArg (algebraMap ℂ (AdjoinRoot f)) (show (3 : ℂ) * (1 / 3) = 1 by norm_num)
  let y := (2 * x - 1) * c
  have hy : y * y = 1 := by
    unfold y
    linear_combination 4 * c ^ 2 * hx + (3 * c + 1) * hc
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hs : s ≠ 1 := by
    intro e
    have he := congrArg (fun p : Equiv.Perm (Fin 2) => p 0) e
    simp [s] at he
  have hs2 : s * s = 1 := by simp [s]
  have casesG : ∀ g : Equiv.Perm (Fin 2), g = 1 ∨ g = s := by
    have hall : ({1, s} : Finset (Equiv.Perm (Fin 2))) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_pair hs.symm]
      simp [Fintype.card_perm]
    intro g
    have hg : g ∈ ({1, s} : Finset (Equiv.Perm (Fin 2))) := hall.symm ▸ Finset.mem_univ g
    simpa using hg
  let u : Equiv.Perm (Fin 2) →* AdjoinRoot f :=
    { toFun := fun g => if g = 1 then 1 else y
      map_one' := if_pos rfl
      map_mul' := by
        intro a b
        rcases casesG a with rfl | rfl <;> rcases casesG b with rfl | rfl <;>
          simp [hs, hs2, hy] }
  let F := MonoidAlgebra.lift ℂ (AdjoinRoot f) (Equiv.Perm (Fin 2)) u
  have hsur : Function.Surjective F := by
    apply (AlgHom.range_eq_top F).mp
    apply top_unique
    rw [← AdjoinRoot.adjoinRoot_eq_top (f := f)]
    apply Algebra.adjoin_le
    apply Set.singleton_subset_iff.mpr
    have hm : y ∈ F.range := by
      refine ⟨MonoidAlgebra.of ℂ _ s, ?_⟩
      change F (MonoidAlgebra.of ℂ (Equiv.Perm (Fin 2)) s) = y
      unfold F
      rw [MonoidAlgebra.lift_of]
      change (if s = 1 then 1 else y) = y
      exact if_neg hs
    let d := algebraMap ℂ (AdjoinRoot f) (1 / 2)
    have hd : 2 * d = 1 := by
      simpa only [map_mul, map_one, map_ofNat] using congrArg (algebraMap ℂ (AdjoinRoot f)) (show (2 : ℂ) * (1 / 2) = 1 by norm_num)
    have he : x = (3 * y + 1) * d := by
      unfold y
      linear_combination -(2 * x - 1) * d * hc - x * hd
    change x ∈ F.range
    rw [he]
    exact F.range.mul_mem (F.range.add_mem (F.range.mul_mem (F.range.natCast_mem 3) hm)
      F.range.one_mem) (F.range.algebraMap_mem _)
  have deg : f.natDegree = 2 := by
    unfold f
    compute_degree!
  have hf : f ≠ 0 := by
    intro e
    simp [e] at deg
  let b := MonoidAlgebra.basis (Equiv.Perm (Fin 2)) ℂ
  have hB := Module.Finite.of_basis b
  have hA := (AdjoinRoot.powerBasis hf).finite
  have dim : Module.finrank ℂ (MonoidAlgebra ℂ (Equiv.Perm (Fin 2))) =
      Module.finrank ℂ (AdjoinRoot f) := by
    rw [Module.finrank_eq_card_basis b, (AdjoinRoot.powerBasis hf).finrank,
      AdjoinRoot.powerBasis_dim, deg]
    simp [Fintype.card_perm]
  have hinj : Function.Injective F.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr hsur
  exact (AlgEquiv.ofBijective F ⟨hinj, hsur⟩).symm
