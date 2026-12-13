import OMAStatements.S_mo_135374
import Mathlib

/-!
Cancel each commutator block and double each nonorientable generator.
In the latter kernel the tail determines the initial entry. Reduction
modulo two has precisely the required image as its kernel.
-/

open OMA.S_mo_135374 in
theorem OMA.solution : type_of% @OMA.S_mo_135374.main := by
  constructor
  · intro g
    have hz : boundaryMap (orientableWord g) = 0 := by
      apply AddMonoidHom.ext
      intro f
      unfold orientableWord
      generalize List.finRange g = l
      induction l with
      | nil => rfl
      | cons i l ih =>
        simp [boundaryMap] at ih ⊢
        omega
    refine ⟨hz, ?_, ?_⟩
    · let T : (boundaryMap (orientableWord g)).ker →+ (Fin (2 * g) → ℤ) :=
        AddSubgroup.subtype _
      refine ⟨AddEquiv.ofBijective T ⟨Subtype.val_injective, ?_⟩⟩
      intro f
      exact ⟨⟨f, by rw [AddMonoidHom.mem_ker, hz]; rfl⟩, rfl⟩
    · rw [hz, AddMonoidHom.range_zero]
      exact ⟨QuotientAddGroup.quotientBot⟩
  · intro m
    let B := boundaryMap (nonOrientableWord m)
    have h (f : Fin (m + 1) → ℤ) : B f = 2 * ∑ i, f i := by
      unfold B nonOrientableWord
      rw [Fin.sum_univ_def]
      generalize List.finRange (m + 1) = l
      induction l with
      | nil => simp [boundaryMap]
      | cons i l ih =>
        simp [boundaryMap] at ih ⊢
        omega
    refine ⟨h, ?_, ?_⟩
    · let T : B.ker →+ (Fin m → ℤ) :=
        { toFun := fun x i => x.val i.succ
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      have he (x : B.ker) : x.val 0 = -∑ i, T x i := by
        have hx := AddMonoidHom.mem_ker.mp x.property
        rw [h, Fin.sum_univ_succ] at hx
        change x.val 0 = -∑ i : Fin m, x.val i.succ
        omega
      refine ⟨AddEquiv.ofBijective T ⟨?_, ?_⟩⟩
      · intro x y e
        apply Subtype.ext
        funext i
        cases i using Fin.cases with
        | zero => rw [he, he y, e]
        | succ i => exact congrFun e i
      · intro f
        refine ⟨⟨Fin.cons (-(∑ i, f i)) f, ?_⟩, ?_⟩
        · rw [AddMonoidHom.mem_ker, h, Fin.sum_univ_succ]
          simp
        · funext i
          simp [T]
    · let q := (Int.castRingHom (ZMod 2)).toAddMonoidHom
      have eq : B.range = q.ker := by
        ext z
        change (∃ f, B f = z) ↔ (z : ZMod 2) = 0
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        constructor
        · rintro ⟨f, rfl⟩
          exact ⟨∑ i, f i, by simpa using h f⟩
        · rintro ⟨k, rfl⟩
          refine ⟨Fin.cons k (fun _ => 0), ?_⟩
          rw [h, Fin.sum_univ_succ]
          simp
      change Nonempty ((ℤ ⧸ B.range) ≃+ ZMod 2)
      rw [eq]
      exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective q ZMod.intCast_surjective⟩
