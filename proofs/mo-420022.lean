import OMAStatements.S_mo_420022
import Mathlib

/-!
Identify the restricted image with the original range and apply rank-nullity.
The two lower bounds and characteristic number identities force zero ranks.
-/

open OMA.S_mo_420022 in
theorem OMA.solution : type_of% @OMA.S_mo_420022.main := by
  have dim {k A B C : Type} [Field k]
      [AddCommGroup A] [Module k A] [FiniteDimensional k A]
      [AddCommGroup B] [Module k B] [FiniteDimensional k B]
      [AddCommGroup C] [Module k C] [FiniteDimensional k C]
      (f : A →ₗ[k] B) (g : B →ₗ[k] C) (h : g.comp f = 0) :
      Module.finrank k (Cohom f g) + Module.finrank k (LinearMap.range f) +
      Module.finrank k (LinearMap.range g) = Module.finrank k B := by
    have le : LinearMap.range f ≤ LinearMap.ker g := LinearMap.range_le_ker_iff.mpr h
    let S := (LinearMap.range f).comap (LinearMap.ker g).subtype
    have e : Module.finrank k S = Module.finrank k (LinearMap.range f) := by
      exact LinearEquiv.finrank_eq
        (show S ≃ₗ[k] LinearMap.range f from
          { toFun := fun x => ⟨x.val.val,x.property⟩
            invFun := fun x => ⟨⟨x.val,le x.property⟩,x.property⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl })
    unfold Cohom
    rw [← e, Submodule.finrank_quotient_add_finrank, add_comm, g.finrank_range_add_finrank_ker]
  refine ⟨@dim, ?_⟩
  intro k _ E _ _ _ a b c d e f g h p n u v ab cd ef one ha hb dual he hf dc hg
  dsimp only
  intro bound total euler noether sig pos
  have x := dim a b ab
  have y := dim c d cd
  have z := dim e f ef
  have A := a.finrank_range_add_finrank_ker
  have C := c.finrank_range_add_finrank_ker
  have D := e.finrank_range_add_finrank_ker
  have G := g.finrank_range_add_finrank_ker
  have H := h.finrank_range_add_finrank_ker
  have I := (LinearMap.range b).finrank_quotient_add_finrank
  have J := (LinearMap.range d).finrank_quotient_add_finrank
  have K := (LinearMap.range f).finrank_quotient_add_finrank
  have L := (LinearMap.range g).finrank_quotient_add_finrank
  have M := (LinearMap.range h).finrank_quotient_add_finrank
  have a0 : Module.finrank k (LinearMap.range a) = 0 := by simp [ha]
  have b0 : Module.finrank k (LinearMap.range b) = 0 := by simp [hb]
  have e0 : Module.finrank k (LinearMap.range e) = 0 := by simp [he]
  have f0 : Module.finrank k (LinearMap.range f) = 0 := by simp [hf]
  have T : Module.finrank k (E 0 2) = Module.finrank k (E 2 0) := dual 0 2
  have U : Module.finrank k (E 2 1) = Module.finrank k (E 0 1) := dual 2 1
  have V : Module.finrank k (E 1 2) = Module.finrank k (E 1 0) := dual 1 2
  have W : Module.finrank k (E 2 2) = Module.finrank k (E 0 0) := dual 2 2
  rw [a0, b0, add_zero, add_zero] at x
  rw [x] at bound euler
  have van : Module.finrank k (LinearMap.range c) + Module.finrank k (LinearMap.range g) = 0 := by
    clear y z A D H I J K L M U V W ef ab cd
    omega
  obtain ⟨vc,vg⟩ := Nat.add_eq_zero_iff.mp van
  have vd := dc.trans vc
  have vh := hg.trans vg
  refine ⟨LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp vc),
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp vd),
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp vg),
    LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp vh), ?_⟩
  rw [vc, vd, add_zero, add_zero] at y
  rw [e0, f0, add_zero, add_zero, V] at z
  rw [a0, zero_add, one] at A
  rw [vc, zero_add] at C
  rw [e0, zero_add] at D
  rw [vg, zero_add, C] at G
  rw [vh, zero_add, D] at H
  rw [b0, add_zero] at I
  rw [vd, add_zero, U] at J
  rw [f0, add_zero, W, one] at K
  rw [vg, add_zero, I] at L
  rw [vh, add_zero, J] at M
  rw [A, x, G, L, y, H, M, z, K, add_comm (Module.finrank k (E 0 1))]
  rw [G] at bound euler
  clear x y z A C D G H I J K L M
  omega
