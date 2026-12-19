import OMAStatements.S_mo_270431
import Mathlib

/-!
Lift the map sending (u,a) to u + a • G through the relation. Differences of solutions factor uniquely through the cyclic quotient.
-/

open OMA.S_mo_270431 in
theorem OMA.solution : type_of% @OMA.S_mo_270431.main := by
  intro D _ Ω _ P δ hδ
  have eqG (G : Kern Ω) : Green P G ↔ P • G = δ := by
    constructor
    · intro h
      ext f g
      exact (h f g).trans (hδ f g).symm
    · intro h f g
      rw [h]
      exact hδ f g
  let make (G : Kern Ω) : D →ₗ[D] Kern Ω :=
    { toFun := fun a => a • G
      map_add' := fun a b => add_smul a b G
      map_smul' := fun a b => mul_smul a b G }
  constructor
  · intro G
    rw [eqG]
    let L : Kern Ω × D →ₗ[D] Kern Ω :=
      (LinearMap.fst D _ _) + (make G).comp (LinearMap.snd D _ _)
    have hl (u : Kern Ω) (a : D) : L (u,a) = u + a • G := rfl
    have form (r) (hr : Retracts P δ G r) (u : Kern Ω) (a : D) :
        r ((Rel P δ).mkQ (u,a)) = u + a • G := by
      conv_lhs => rw [show (u,a) = (u,0) + a • ((0,1) : Kern Ω × D) by ext <;> simp]
      rw [map_add, map_add, map_smul, map_smul, hr.1, hr.2]
    constructor
    · intro h
      have hk : Rel P δ ≤ LinearMap.ker L := by
        apply Submodule.span_le.mpr
        rintro _ (rfl : _ = (δ,-P))
        change L (δ,-P) = 0
        rw [hl, neg_smul, h, add_neg_cancel]
      refine ⟨(Rel P δ).liftQ L hk, ⟨?_,?_⟩, ?_⟩
      · intro u
        change L (u,0) = u
        rw [hl, zero_smul, add_zero]
      · change L (0,1) = G
        rw [hl, one_smul, zero_add]
      · intro r hr
        apply LinearMap.ext
        intro x
        obtain ⟨⟨u,a⟩,rfl⟩ := (Rel P δ).mkQ_surjective x
        exact form r hr u a
    · rintro ⟨r,hr,_⟩
      have h := form r hr δ (-P)
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.subset_span (Set.mem_singleton _)), map_zero, neg_smul, ← sub_eq_add_neg] at h
      exact (sub_eq_zero.mp h.symm).symm
  · intro G hg H
    rw [eqG] at hg ⊢
    let C := Cyclic P
    have form (f : (D ⧸ C) →ₗ[D] Kern Ω) (a : D) :
        f (C.mkQ a) = a • f (C.mkQ 1) := by
      rw [← map_smul, ← map_smul, smul_eq_mul, mul_one]
    constructor
    · intro h
      have hk : C ≤ LinearMap.ker (make (H-G)) := by
        apply Submodule.span_le.mpr
        intro x hx
        have e : x = P := hx
        subst x
        change P • (H-G) = 0
        rw [smul_sub, h, hg, sub_self]
      refine ⟨C.liftQ _ hk, ?_, ?_⟩
      · change H = G + (1 : D) • (H-G)
        rw [one_smul, add_sub_cancel]
      · intro f hf
        apply LinearMap.ext
        intro x
        obtain ⟨a,rfl⟩ := C.mkQ_surjective x
        change f (C.mkQ a) = a • (H-G)
        rw [form, hf, add_sub_cancel_left]
    · rintro ⟨f,rfl,_⟩
      have h := form f P
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr
        (Submodule.subset_span (Set.mem_singleton _)), map_zero] at h
      rw [smul_add, hg, ← h, add_zero]
