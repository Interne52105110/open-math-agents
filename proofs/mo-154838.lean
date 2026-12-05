import OMAStatements.S_mo_154838
import Mathlib

/-!
The subgroups of Θ form a group filter basis (closed under intersection, each contains a normal
member of Θ, which gives the conjugation axiom). Its topology is a group topology whose
neighbourhoods of x are the cosets x V; normality turns them into the cosets V x. The right
uniform structure of this topological group has the stated basis, and the separation hypothesis
gives T0, hence T2 for a topological group.
-/

theorem OMA.solution : type_of% @OMA.S_mo_154838.main := by
  intro G _ Θ hne hsep hinf hnorm
  let B : GroupFilterBasis G :=
    { sets := (fun V : Subgroup G => (V : Set G)) '' Θ
      nonempty := hne.image _
      inter_sets := by
        rintro _ _ ⟨V, hV, rfl⟩ ⟨W, hW, rfl⟩
        exact ⟨((V ⊓ W : Subgroup G) : Set G), ⟨V ⊓ W, hinf V hV W hW, rfl⟩,
          (Subgroup.coe_inf V W).subset⟩
      one' := by
        rintro _ ⟨V, -, rfl⟩
        exact V.one_mem
      mul' := by
        rintro _ ⟨V, hV, rfl⟩
        refine ⟨V, ⟨V, hV, rfl⟩, ?_⟩
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact V.mul_mem ha hb
      inv' := by
        rintro _ ⟨V, hV, rfl⟩
        exact ⟨V, ⟨V, hV, rfl⟩, fun x hx => V.inv_mem hx⟩
      conj' := by
        rintro x₀ _ ⟨V, hV, rfl⟩
        obtain ⟨W, hW, hWn, hWV⟩ := hnorm V hV
        exact ⟨W, ⟨W, hW, rfl⟩, fun x hx => hWV (hWn.conj_mem x hx x₀)⟩ }
  let t : TopologicalSpace G := B.topology
  have hT : IsTopologicalGroup G := B.isTopologicalGroup
  have L : ∀ x : G, (nhds x).HasBasis (· ∈ Θ) (fun V : Subgroup G => {y | x⁻¹ * y ∈ V}) := by
    intro x
    refine (B.nhds_hasBasis x).to_hasBasis ?_ ?_
    · rintro _ ⟨V, hV, rfl⟩
      exact ⟨V, hV, fun y hy => ⟨x⁻¹ * y, hy, mul_inv_cancel_left x y⟩⟩
    · intro V hV
      refine ⟨V, ⟨V, hV, rfl⟩, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      show x⁻¹ * (x * v) ∈ V
      rw [inv_mul_cancel_left]
      exact hv
  have R : ∀ x : G, (nhds x).HasBasis (· ∈ Θ) (fun V : Subgroup G => {y | y * x⁻¹ ∈ V}) := by
    intro x
    refine (L x).to_hasBasis ?_ ?_
    · intro V hV
      obtain ⟨W, hW, hWn, hWV⟩ := hnorm V hV
      refine ⟨W, hW, fun y hy => hWV ?_⟩
      have h1 := hWn.conj_mem _ hy x⁻¹
      have e : x⁻¹ * (y * x⁻¹) * x⁻¹⁻¹ = x⁻¹ * y := by group
      rw [e] at h1
      exact h1
    · intro V hV
      obtain ⟨W, hW, hWn, hWV⟩ := hnorm V hV
      refine ⟨W, hW, fun y hy => hWV ?_⟩
      have h1 := hWn.conj_mem _ hy x
      have e : x * (x⁻¹ * y) * x⁻¹ = y * x⁻¹ := by group
      rw [e] at h1
      exact h1
  have N1 : (nhds (1 : G)).HasBasis (· ∈ Θ) (fun V : Subgroup G => (V : Set G)) :=
    B.nhds_one_hasBasis.to_hasBasis (by rintro _ ⟨V, hV, rfl⟩; exact ⟨V, hV, subset_rfl⟩)
      (fun V hV => ⟨V, ⟨V, hV, rfl⟩, subset_rfl⟩)
  have h0 : T0Space G := by
    refine ⟨fun x y hxy => ?_⟩
    have key : x⁻¹ * y = 1 := hsep _ fun V hV => by
      have hm : {z | x⁻¹ * z ∈ V} ∈ nhds y := by
        rw [← hxy.nhds_eq]
        exact (L x).mem_of_mem hV
      have hy : y ∈ {z | x⁻¹ * z ∈ V} := mem_of_mem_nhds hm
      exact hy
    exact inv_mul_eq_one.mp key
  have h2 : T2Space G := inferInstance
  let u : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
  exact ⟨u, hT, h2, R, L, N1.comap (fun p : G × G => p.2 * p.1⁻¹)⟩
