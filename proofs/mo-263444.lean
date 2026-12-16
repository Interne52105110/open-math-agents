import OMAStatements.S_mo_263444
import Mathlib

/-!
Compose two distinct coordinates of the proposed map with q.
The scalar twists cancel, producing a linear surjection onto two copies
of a nonzero finite dimensional space from just one copy.
-/

theorem OMA.solution : type_of% @OMA.S_mo_263444.main := by
  intro p hp K _ _ V q hq _ hsur
  rintro ⟨f, hf, hs⟩
  let i : Fin (p - 1) := ⟨0, by omega⟩
  let j : Fin (p - 1) := ⟨1, by omega⟩
  have hji : j ≠ i := by simp [j, i]
  let L : V →ₗ[K] V × V :=
    { toFun := fun v => (q (f v i), q (f v j))
      map_add' := by intro x y; rw [map_add]; exact Prod.ext (map_add q (f x i) (f y i)) (map_add q (f x j) (f y j))
      map_smul' := by intro a x; rw [hs]; exact Prod.ext (hq a (f x i)) (hq a (f x j)) }
  have hL : Function.Surjective L := by
    rintro ⟨x, y⟩
    obtain ⟨a, rfl⟩ := hsur x
    obtain ⟨b, rfl⟩ := hsur y
    obtain ⟨v, hv⟩ := hf (fun k => if k = i then a else b)
    refine ⟨v, ?_⟩
    change (q (f v i), q (f v j)) = _
    rw [hv]
    simp [hji]
  have h := LinearMap.finrank_le_finrank_of_surjective hL
  rw [Module.finrank_prod] at h
  have hd : Module.finrank K V = p - 1 := by simp [V]
  omega
