import OMAStatements.S_mo_507723
import Mathlib

/-!
Lift each entry by the Chinese remainder equivalence. The two projections
jointly detect equality, including the defining symplectic equation.
-/

open OMA.S_mo_507723 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_507723.main := by
  intro m n k h
  let e := ZMod.chineseRemainder h
  let f := ZMod.castHom (dvd_mul_right m n) (ZMod m)
  let g := ZMod.castHom (dvd_mul_left n m) (ZMod n)
  have hf : f = (RingHom.fst _ _).comp e.toRingHom := Subsingleton.elim _ _
  have hg : g = (RingHom.snd _ _).comp e.toRingHom := Subsingleton.elim _ _
  let I := Fin k ⊕ Fin k
  have inj (A B : Matrix I I (ZMod (m * n))) (u : A.map f = B.map f)
      (v : A.map g = B.map g) : A = B := by
    rw [hf] at u
    rw [hg] at v
    exact Matrix.ext fun i j => e.injective (Prod.ext (congrFun (congrFun u i) j)
      (congrFun (congrFun v i) j))
  refine ⟨fun _ _ => ⟨Matrix.map_mul, Matrix.map_mul⟩,
    fun _ ha => ⟨SymplecticGroup.map_mem ha f, SymplecticGroup.map_mem ha g⟩, ?_⟩
  intro B hb C hc
  let A : Matrix I I (ZMod (m * n)) := Matrix.of fun i j => e.symm (B i j, C i j)
  have u : A.map f = B := by
    rw [hf]
    exact Matrix.ext fun i j => congrArg Prod.fst (e.apply_symm_apply (B i j, C i j))
  have v : A.map g = C := by
    rw [hg]
    exact Matrix.ext fun i j => congrArg Prod.snd (e.apply_symm_apply (B i j, C i j))
  refine ⟨A, ⟨?_, u, v⟩, fun D hd => inj D A (hd.2.1.trans u.symm) (hd.2.2.trans v.symm)⟩
  apply SymplecticGroup.mem_iff.mpr
  apply inj
  · rw [Matrix.map_mul, Matrix.map_mul, map_J, transpose_map, u]
    exact SymplecticGroup.mem_iff.mp hb
  · rw [Matrix.map_mul, Matrix.map_mul, map_J, transpose_map, v]
    exact SymplecticGroup.mem_iff.mp hc
