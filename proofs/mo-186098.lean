import OMAStatements.S_mo_186098
import Mathlib

/-!
Use the algebra of pairs in degree zero. Factoring the diagonal after
the first projection would force surjectivity. For the identity, the
two complementary idempotents give a nonzero tensor killed by multiplication.
-/

open OMA.S_mo_186098 CategoryTheory HomotopicalAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_186098.main := by
  intro k _
  let G := fun n : ℕ => if n = 0 then (⊤ : Submodule k (k × k)) else ⊥
  have int : DirectSum.IsInternal G := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · intro i
      by_cases h : i = 0
      · subst i
        have e : (⨆ j, ⨆ (_ : j ≠ 0), G j) = ⊥ := by
          refine eq_bot_iff.mpr (iSup_le fun j => iSup_le fun hj => ?_)
          simp [G, hj]
        rw [e]
        exact disjoint_bot_right
      · simp [G, h]
    · exact top_unique ((show ⊤ ≤ G 0 by simp [G]).trans (le_iSup G 0))
  let A : DGA k := {
    carrier := k × k
    grade := G
    internal := int
    one_mem := by simp [G]
    mul_mem := by
      intro p q x y hx hy
      by_cases hp : p = 0
      · by_cases hq : q = 0
        · simp [G,hp,hq]
        · simp [G,hq] at hy
          simp [hy]
      · simp [G,hp] at hx
        simp [hx]
    d := 0
    d_mem := by intros; simp
    d_sq := by simp
    leibniz := by intros; simp }
  have mem (x : k × k) : x ∈ G 0 := by simp [G]
  constructor
  · rintro ⟨M, hw, hc⟩
    let e := (AlgHom.fst k k k).prod (AlgHom.fst k k k)
    let f : A ⟶ A := OMA.S_mo_186098.Hom.mk e (by
      intro n x h
      by_cases hn : n = 0
      · subst n
        exact mem _
      · change x ∈ G n at h
        simp [G,hn] at h
        rw [h, map_zero]
        exact Submodule.zero_mem _) (fun _ => map_zero e)
    let F := MorphismProperty.factorizationData (cofibrations (DGA k))
      (trivialFibrations (DGA k)) f
    have sur := (hc F.i).mp F.hi
    have quasi := (hw F.p).mp F.hp.2
    obtain ⟨x,hx,_,he⟩ := (quasi 0).1 (0,1) (mem _) rfl
    obtain ⟨y,_,hy⟩ := sur 0 x hx
    change (0,1) - F.p.hom x ∈ (⊥ : Submodule k (k × k)) at he
    rw [Submodule.mem_bot, sub_eq_zero, ← hy] at he
    change (0,1) = (F.i ≫ F.p).hom y at he
    rw [F.fac] at he
    change ((0,1) : k × k) = (y.1,y.1) at he
    exact zero_ne_one ((congrArg Prod.fst he).trans (congrArg Prod.snd he).symm)
  · rintro ⟨M, _, hf⟩
    let f := 𝟙 A
    have iso := (hf f).mp (by rw [← fibration_iff]; infer_instance)
    let V := (nextProducts f 0 0).comap (A.grade 0).subtype
    obtain ⟨e,he⟩ := (iso 0 0).2
    let b : OMA.S_mo_186098.image f 0 := ⟨(1,0), (1,0), mem _, rfl⟩
    let x : A.grade 0 := ⟨(0,1), mem _⟩
    have z : productElement b x = (0 : products f 0 0) := by
      apply Subtype.ext
      change ((1,0) : k × k) * (0,1) = 0
      exact Prod.ext (mul_zero (1 : k)) (zero_mul (1 : k))
    have ht : TensorProduct.tmul k b (V.mkQ x) = 0 := by
      apply e.injective
      rw [map_zero]
      exact (he b x).trans (by rw [z, map_zero])
    let l : OMA.S_mo_186098.image f 0 →ₗ[k] k :=
      (LinearMap.fst k k k).comp (OMA.S_mo_186098.image f 0).subtype
    have h := congrArg (TensorProduct.map l (LinearMap.id : (A.grade 0 ⧸ V) →ₗ[k] _)) ht
    rw [TensorProduct.map_tmul, LinearMap.id_apply, map_zero, show l b = 1 from rfl] at h
    have h' := congrArg (TensorProduct.lid k (A.grade 0 ⧸ V)) h
    rw [TensorProduct.lid_tmul, one_smul, map_zero] at h'
    have hx : x ∈ V := (Submodule.Quotient.mk_eq_zero V).mp h'
    change ((0,1) : k × k) ∈ (⊥ : Submodule k (k × k)) at hx
    simp at hx
