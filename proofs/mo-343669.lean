import OMAStatements.S_mo_343669
import Mathlib

/-!
The degree-zero cycles form a Lie subalgebra: by the Leibniz rule in bidegree (0, 0), whose
index transports are along definitionally equal types, `d [x, y]` vanishes for cycles `x, y`.
A Lie map into `A 0` landing in the cycles is then the same as a Lie map into this subalgebra.
-/

theorem OMA.solution : type_of% @OMA.S_mo_343669.main := by
  intro R _ A _ _ L g _ _
  have hb : ∀ x y : A 0, @Eq (A 0) (L.bracket 0 0 x y) ⁅x, y⁆ := fun x y => L.bracket_zero x y
  have hl : ∀ x y : A 0, @Eq (A 1) (L.d 0 (L.bracket 0 0 x y))
      (id (α := A 1) (L.bracket 1 0 (L.d 0 x) y) +
        OMA.S_mo_343669.koszul R 0 1 • id (α := A 1) (L.bracket 0 1 x (L.d 0 y))) :=
    fun x y => L.leibniz 0 0 x y
  have hclosed : ∀ x y : A 0, L.d 0 x = 0 → L.d 0 y = 0 → L.d 0 ⁅x, y⁆ = 0 := by
    intro x y hx hy
    rw [← hb x y, hl x y, hx, hy]
    simp only [map_zero, LinearMap.zero_apply, id_eq, smul_zero, add_zero]
  obtain ⟨Z, hZ⟩ : ∃ Z : LieSubalgebra R (A 0), ∀ x, x ∈ Z ↔ L.d 0 x = 0 :=
    ⟨{ LinearMap.ker (L.d 0) with lie_mem' := fun {x y} hx hy => hclosed x y hx hy },
      fun _ => Iff.rfl⟩
  let F : {f : g →ₗ⁅R⁆ A 0 // ∀ x, L.d 0 (f x) = 0} → (g →ₗ⁅R⁆ Z) := fun f =>
    { toFun := fun x => ⟨f.val x, (hZ _).mpr (f.property x)⟩,
      map_add' := fun x y => Subtype.ext (map_add f.val x y),
      map_smul' := fun c x => Subtype.ext (map_smul f.val c x),
      map_lie' := fun {x y} => Subtype.ext (LieHom.map_lie f.val x y) }
  let G : (g →ₗ⁅R⁆ Z) → {f : g →ₗ⁅R⁆ A 0 // ∀ x, L.d 0 (f x) = 0} := fun h =>
    ⟨Z.incl.comp h, fun x => (hZ _).mp (h x).property⟩
  refine ⟨Z, hZ, Equiv.mk F G (fun f => Subtype.ext (LieHom.ext fun _ => rfl))
    (fun h => LieHom.ext fun _ => rfl), fun _ _ => rfl⟩
