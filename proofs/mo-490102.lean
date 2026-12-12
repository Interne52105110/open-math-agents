import OMAStatements.S_mo_490102
import Mathlib

/-!
Let `K` be the closure. The diagonal `{(g, g)}` lies in `K` since the free generators generate.
The set `{w | (1, w) ∈ K}` is a normal subgroup (conjugate by `(g, g)`) containing `R`, hence it
contains `normalClosure R = ker θ`. Then `(u, v) = (u, u) * (1, u⁻¹ v)`. Conversely each
generator lies in the fiber product, since `R ⊆ ker θ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_490102.main := by
  intro r B _ θ R _ hker
  set K := Subgroup.closure (Set.range (fun i : Fin r => (FreeGroup.of i, FreeGroup.of i)) ∪
    (fun w : FreeGroup (Fin r) => ((1 : FreeGroup (Fin r)), w)) '' R) with hK
  have hdiag : ∀ g : FreeGroup (Fin r), (g, g) ∈ K := by
    have h1 : Subgroup.closure (Set.range (FreeGroup.of : Fin r → FreeGroup (Fin r))) ≤
        K.comap ((MonoidHom.id (FreeGroup (Fin r))).prod (MonoidHom.id _)) := by
      rw [Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact Subgroup.mem_comap.mpr
        (Subgroup.subset_closure (Set.mem_union_left _ (Set.mem_range_self i)))
    rw [FreeGroup.closure_range_of] at h1
    intro g
    exact Subgroup.mem_comap.mp (h1 (Subgroup.mem_top g))
  have hker' : ∀ w ∈ θ.ker, ((1 : FreeGroup (Fin r)), w) ∈ K := by
    let H := K.comap (MonoidHom.inr (FreeGroup (Fin r)) (FreeGroup (Fin r)))
    have Hn : H.Normal := ⟨fun w hw g => by
      have hw' : ((1 : FreeGroup (Fin r)), w) ∈ K := hw
      have e : ((g, g) * (1, w) * (g, g)⁻¹ : FreeGroup (Fin r) × FreeGroup (Fin r)) =
          (1, g * w * g⁻¹) := Prod.ext (by simp) rfl
      have h3 := K.mul_mem (K.mul_mem (hdiag g) hw') (K.inv_mem (hdiag g))
      rw [e] at h3
      exact Subgroup.mem_comap.mpr h3⟩
    have hRH : R ⊆ H := fun w hw => Subgroup.mem_comap.mpr
      (Subgroup.subset_closure (Set.mem_union_right _ (Set.mem_image_of_mem _ hw)))
    intro w hw
    rw [hker] at hw
    exact Subgroup.mem_comap.mp (Subgroup.normalClosure_le_normal hRH hw)
  apply le_antisymm
  · rintro ⟨u, v⟩ (h : θ u = θ v)
    have hk : u⁻¹ * v ∈ θ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]
    have h2 := K.mul_mem (hdiag u) (hker' _ hk)
    rwa [Prod.mk_mul_mk, mul_one, mul_inv_cancel_left] at h2
  · rw [hK, Subgroup.closure_le]
    rintro _ (⟨i, rfl⟩ | ⟨w, hw, rfl⟩)
    · exact (rfl : θ (FreeGroup.of i) = θ (FreeGroup.of i))
    · show θ 1 = θ w
      rw [map_one, eq_comm, ← MonoidHom.mem_ker, hker]
      exact Subgroup.subset_normalClosure hw
