import OMAStatements.S_mo_293007
import Mathlib

/-!
Use the Steenrod identity twice to compare squares of cohomologous cycles.
For the example take a zero differential and zero cup product over the field of two elements, with multiplication in positive indices.
-/

open OMA.S_mo_293007 in
theorem OMA.solution : type_of% @OMA.S_mo_293007.main := by
  have hz {A : Type} [AddCommGroup A] (S : SteenrodDGA A) (i : ℕ) (x : A) :
      S.cupI i 0 x = 0 ∧ S.cupI i x 0 = 0 := by
    constructor
    · apply add_left_cancel (a := S.cupI i 0 x)
      rw [← S.cupI_add_left, zero_add, add_zero]
    · apply add_left_cancel (a := S.cupI i x 0)
      rw [← S.cupI_add_right, zero_add, add_zero]
  have cyc {A : Type} [AddCommGroup A] (S : SteenrodDGA A) (i : ℕ) (x : A)
      (hx : IsCocycle S.toChar2DGA x) : IsCocycle S.toChar2DGA (S.cupI (i+1) x x) := by
    unfold IsCocycle at *
    rw [S.steenrod, hx, (hz _ _ _).1, (hz _ _ _).2, zero_add, zero_add, S.char2]
  refine ⟨?_, fun _ _ _ _ _ _ f i x => f.map_cupI (i+1) x x, ?_, ?_⟩
  · intro A _ S i
    refine ⟨cyc S i, ?_, ?_⟩
    · rintro x y hx hy ⟨u, hu⟩
      unfold IsCocycle at hx hy
      have low : S.d (S.cupI i u u) = S.cupI i (S.d u) u + S.cupI i u (S.d u) := by
        cases i with
        | zero => simp only [S.cupI_zero, S.leibniz]
        | succ k => rw [S.steenrod, add_assoc, S.char2, add_zero]
      refine ⟨S.cupI (i+1) x u + S.cupI (i+1) u y + S.cupI i u u, ?_⟩
      rw [S.d_add, S.d_add, low, S.steenrod (i) x u, S.steenrod i u y, hx, hy, hu,
        (hz _ _ _).1, (hz _ _ _).2, zero_add, add_zero,
        S.cupI_add_right, S.cupI_add_left, S.cupI_add_left, S.cupI_add_right]
      calc
        _ = S.cupI (i+1) x x + S.cupI (i+1) y y +
            (S.cupI (i+1) x y + S.cupI (i+1) x y) +
            (S.cupI i x u + S.cupI i x u) + (S.cupI i u x + S.cupI i u x) +
            (S.cupI i u y + S.cupI i u y) + (S.cupI i y u + S.cupI i y u) := by abel
        _ = _ := by simp only [S.char2, add_zero]
    · intro x y hx hy
      unfold IsCocycle at hx hy
      refine ⟨S.cupI (i+1+1) x y, ?_⟩
      rw [S.steenrod, hx, hy, (hz _ _ _).1, (hz _ _ _).2, zero_add, zero_add,
        S.cupI_add_left, S.cupI_add_right, S.cupI_add_right]
      symm
      calc
        _ = S.cupI (i+1) x y + S.cupI (i+1) y x +
            (S.cupI (i+1) x x + S.cupI (i+1) x x) +
            (S.cupI (i+1) y y + S.cupI (i+1) y y) := by abel
        _ = _ := by simp only [S.char2, add_zero]
  · intro A B _ _ S D h i x hx hn
    have aux (g : DGAMor S.toChar2DGA D) (hg : IsCohomInj g)
        (e : g.toFun (S.cupI (i+1) x x) = 0) : False :=
      hn (hg _ (cyc S i x hx) ⟨D.d 0, (D.d_sq 0).trans e.symm⟩)
    exact ⟨fun f hf => aux f.toDGAMor hf (f.map_cupI (i+1) x x), aux⟩
  · have two : ∀ x : ZMod 2, x+x = 0 := by decide
    let D : Char2DGA (ZMod 2) :=
      ⟨two, fun _ => 0, by simp, fun _ => rfl, fun _ _ => 0,
        by simp, by simp, fun _ _ _ => rfl, by simp⟩
    have comm : IsStrictComm D := fun _ _ => rfl
    let S : SteenrodDGA (ZMod 2) := {
      toChar2DGA := D
      cupI := fun i x y => if i = 0 then 0 else x*y
      cupI_zero := fun _ _ => rfl
      cupI_add_left := by intro i x y z; split <;> simp [add_mul]
      cupI_add_right := by intro i x y z; split <;> simp [mul_add]
      steenrod := by
        intro i x y
        by_cases h : i = 0
        · simp [D, h]
        · simp [D, h, mul_comm y x, two] }
    let g : DGAMor S.toChar2DGA D := ⟨id, fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
    refine ⟨ZMod 2, inferInstance, S, ZMod 2, inferInstance, D, comm,
      ⟨g, fun _ _ h => h, fun y hy => ⟨y,hy,0,(two y).symm⟩⟩, ?_⟩
    intro f hf
    have e := f.map_cupI 1 1 1
    change f.toFun (1*1) = 0 at e
    rw [one_mul] at e
    obtain ⟨u,hu⟩ := hf 1 rfl ⟨0,e.symm⟩
    exact zero_ne_one (α := ZMod 2) hu
