import OMAStatements.S_mo_202688
import Mathlib

/-!
Multiplication by epsilon sends the scalar coordinate to the second coordinate.
Epsilon annihilates the trivial module, so a section cannot lift one.
-/

open OMA.S_mo_202688 in
theorem OMA.solution : type_of% @OMA.S_mo_202688.main := by
  intro k _
  have he (z : DualNumber k) : mulEps k z = TrivSqZeroExt.inr z.fst := by
    change DualNumber.eps * z = _
    apply TrivSqZeroExt.ext
    · simp
    · rw [DualNumber.snd_mul]
      simp
  have ha (z : DualNumber k) : z ∈ LinearMap.ker (augMap k) ↔ z.fst = 0 := by
    rw [LinearMap.mem_ker]
    change TrivialMod.mk z.fst = TrivialMod.mk (0 : k) ↔ _
    exact ⟨fun h => congrArg TrivialMod.val h, congrArg TrivialMod.mk⟩
  have hm (z : DualNumber k) : z ∈ LinearMap.ker (mulEps k) ↔ z.fst = 0 := by
    rw [LinearMap.mem_ker, he]
    constructor
    · exact fun h => congrArg TrivSqZeroExt.snd h
    · intro h
      rw [h]
      rfl
  have hr (z : DualNumber k) : z ∈ LinearMap.range (mulEps k) ↔ z.fst = 0 := by
    constructor
    · rintro ⟨y, rfl⟩
      rw [he]
      rfl
    · intro h
      refine ⟨TrivSqZeroExt.inl z.snd, ?_⟩
      rw [he]
      exact TrivSqZeroExt.ext h.symm rfl
  have hz (x : TrivialMod k) : (DualNumber.eps : DualNumber k) • x = 0 :=
    congrArg TrivialMod.mk (zero_mul x.val)
  refine ⟨Submodule.ext fun z => (hr z).trans (hm z).symm,
    Submodule.ext fun z => (hr z).trans (ha z).symm, ?_, ?_, ?_, ?_⟩
  · exact fun x => ⟨TrivSqZeroExt.inl x.val, rfl⟩
  · intro f
    apply LinearMap.ext
    intro z
    change f ((DualNumber.eps : DualNumber k) • z) = 0
    rw [map_smul, hz]
  · exact ⟨{
      toFun := fun f => (f 1).val
      invFun := fun a => LinearMap.toSpanSingleton (DualNumber k) (TrivialMod k) (TrivialMod.mk a)
      left_inv := fun f => LinearMap.ext fun z => by
        change z • f 1 = f z
        rw [← map_smul, smul_eq_mul, mul_one]
      right_inv := fun a => congrArg TrivialMod.val (one_smul (DualNumber k) (TrivialMod.mk a))
    }⟩
  · rintro ⟨s, hs⟩
    let x : TrivialMod k := ⟨1⟩
    have h : s x ∈ LinearMap.ker (mulEps k) := by
      rw [LinearMap.mem_ker]
      change (DualNumber.eps : DualNumber k) • s x = 0
      rw [← map_smul, hz, map_zero]
    exact (one_ne_zero : (1 : k) ≠ 0) ((congrArg TrivialMod.val (hs x)).symm.trans ((hm _).mp h))
