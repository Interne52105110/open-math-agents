import OMAStatements.S_mo_296284
import Mathlib

/-!
The image is free over the PID, so the differential splits onto its image.
Subtract the lifted image to project onto cycles, then pass to cohomology.
-/

open OMA.S_mo_296284 in
theorem OMA.solution : type_of% @OMA.S_mo_296284.main := by
  intro R _ _ _ C _ _ _ _ d hd
  have split (n : ℕ) : ∃ p : C n →ₗ[R] LinearMap.ker (d n),
      ∀ z : LinearMap.ker (d n), p z.val = z := by
    let f := (d n).rangeRestrict
    obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (by
        rintro ⟨y, x, rfl⟩
        exact ⟨x, rfl⟩))
    let p := (LinearMap.id : C n →ₗ[R] C n) - s.comp f
    have hp (x : C n) : p x ∈ LinearMap.ker (d n) := by
      have h : f (s (f x)) = f x := DFunLike.congr_fun hs (f x)
      change d n (x - s (f x)) = 0
      rw [map_sub, sub_eq_zero]
      exact congrArg Subtype.val h.symm
    refine ⟨p.codRestrict _ hp, fun z => Subtype.ext ?_⟩
    have hz : f z.val = 0 := Subtype.ext z.property
    change z.val - s (f z.val) = z.val
    rw [hz, map_zero, sub_zero]
  choose p hp using split
  let B (n : ℕ) := (LinearMap.range (d n)).comap (LinearMap.ker (d (n+1))).subtype
  let φ : ∀ n : ℕ, C n →ₗ[R] cohom d n := fun n => by
    cases n with
    | zero => exact p 0
    | succ m => exact (B m).mkQ.comp (p (m+1))
  have hz (n : ℕ) (z : LinearMap.ker (d (n+1))) :
      φ (n+1) z.val = Submodule.Quotient.mk z :=
    congrArg (B n).mkQ (hp (n+1) z)
  refine ⟨φ, ?_, hp 0, hz⟩
  intro n x
  let z : LinearMap.ker (d (n+1)) := ⟨d n x, hd n x⟩
  change φ (n+1) z.val = 0
  rw [hz]
  exact (Submodule.Quotient.mk_eq_zero (B n)).mpr ⟨x, rfl⟩
