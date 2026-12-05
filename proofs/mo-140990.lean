import OMAStatements.S_mo_140990
import Mathlib

/-!
Part 1: a normal subgroup inside H lies inside the normal core, and the quotient by the core is the
continuous image of the quotient by N. Part 2: take N to be the whole group. Part 3: the example group is
discrete and infinite; the kernel of the first projection has a finite quotient.
-/

theorem OMA.solution : type_of% @OMA.S_mo_140990.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ _ _ H
    constructor
    · rintro ⟨N, hN, hNH, hc⟩
      have hle : N ≤ Subgroup.comap (MonoidHom.id G) H.normalCore :=
        fun x hx => Subgroup.normal_le_normalCore.mpr hNH hx
      let φ := QuotientGroup.map N H.normalCore (MonoidHom.id G) hle
      have hφ : Continuous φ :=
        (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr QuotientGroup.continuous_mk
      refine Function.Surjective.compactSpace hφ ?_
      intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨(g : G ⧸ N), rfl⟩
    · intro hc
      exact ⟨H.normalCore, inferInstance, Subgroup.normalCore_le H, hc⟩
  · intro G _ _ _
    have := QuotientGroup.subsingleton_quotient_top (G := G)
    exact ⟨⊤, inferInstance, inferInstance⟩
  · have htg : IsTopologicalGroup OMA.S_mo_140990.ExampleGroup :=
      { continuous_mul := continuous_of_discreteTopology
        continuous_inv := continuous_of_discreteTopology }
    refine ⟨inferInstance, htg, ?_, ?_, ?_⟩
    · intro hc
      have := finite_of_compact_of_discrete (X := OMA.S_mo_140990.ExampleGroup)
      exact not_finite OMA.S_mo_140990.ExampleGroup
    · refine ⟨(Equiv.swap 0 1, 1), (Equiv.swap 1 2, 1), fun h => ?_⟩
      have h0 := congrArg (fun p : OMA.S_mo_140990.ExampleGroup => p.1 0) h
      revert h0
      decide
    · refine ⟨(MonoidHom.fst (Equiv.Perm (Fin 3)) (Multiplicative ℤ)).ker, inferInstance, ?_, ?_⟩
      · intro h
        have hm : ((Equiv.swap 0 1, 1) : OMA.S_mo_140990.ExampleGroup) ∈
            (MonoidHom.fst (Equiv.Perm (Fin 3)) (Multiplicative ℤ)).ker := h ▸ Subgroup.mem_top _
        rw [MonoidHom.mem_ker] at hm
        revert hm
        decide
      · have hs : Function.Surjective (fun σ : Equiv.Perm (Fin 3) =>
            (QuotientGroup.mk ((σ, 1) : OMA.S_mo_140990.ExampleGroup) : OMA.S_mo_140990.ExampleGroup ⧸
              (MonoidHom.fst (Equiv.Perm (Fin 3)) (Multiplicative ℤ)).ker)) := by
          intro q
          obtain ⟨p, rfl⟩ := QuotientGroup.mk_surjective q
          refine ⟨p.1, QuotientGroup.eq.mpr ?_⟩
          rw [MonoidHom.mem_ker]
          simp
        have := Finite.of_surjective _ hs
        infer_instance
