import OMAStatements.S_mo_333751
import Mathlib

/-!
A Lie module map `f : V → G` gives the lift `(x, m) ↦ f m`; conversely a lift `d` gives the
map `m ↦ d (0, m)`, which is a Lie module map by the lift identity at `(x, 0, 0, n)`. Since
`d (x, 0) = 0`, a lift only depends on the second coordinate, so the two maps are inverse.
The second part is the Leibniz form of the Jacobi identity.
-/

theorem OMA.solution : type_of% @OMA.S_mo_333751.main := by
  intro k _ G _ _ V _ _ _ _
  refine ⟨⟨{ toFun := fun f => ⟨(f : V →ₗ[k] G).comp (LinearMap.snd k G V),
                ⟨fun _ => by
                  show f (0 : V) = 0
                  exact map_zero f,
                 fun x y m n => by
                  show f (⁅x, n⁆ - ⁅y, m⁆) = ⁅x, f n⁆ - ⁅y, f m⁆
                  rw [map_sub, LieModuleHom.map_lie, LieModuleHom.map_lie]⟩⟩
             invFun := fun d =>
              { toFun := fun m => d.val (0, m)
                map_add' := by
                  intro m n
                  show d.val (0, m + n) = d.val (0, m) + d.val (0, n)
                  rw [← map_add, Prod.mk_add_mk, add_zero]
                map_smul' := by
                  intro c m
                  show d.val (0, c • m) = c • d.val (0, m)
                  rw [← map_smul, Prod.smul_mk, smul_zero]
                map_lie' := by
                  intro x n
                  have h := d.property.2 x 0 0 n
                  simp only [lie_zero, zero_lie, sub_zero] at h
                  exact h }
             left_inv := by
              intro f
              apply LieModuleHom.ext
              intro m
              rfl
             right_inv := by
              intro d
              apply Subtype.ext
              apply LinearMap.ext
              rintro ⟨x, m⟩
              show d.val (0, m) = d.val (x, m)
              have hxm : ((x, m) : G × V) = (x, 0) + (0, m) := by
                rw [Prod.mk_add_mk, add_zero, zero_add]
              rw [hxm, map_add, d.property.1 x, zero_add] }, fun _ _ _ => rfl⟩,
    fun x y z => leibniz_lie x y z⟩
