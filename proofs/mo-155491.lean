import OMAStatements.S_mo_155491
import Mathlib

/-!
The inclusion of invariant cycles induces the comparison map.
Average a primitive to prove injectivity and a cycle to prove surjectivity.
-/

open OMA.S_mo_155491 in
theorem OMA.solution : type_of% @OMA.S_mo_155491.main := by
  intro k G _ _ _ hc C _ _ _ _ d _ hd
  let D := dInv C d hd
  have forget (m : ℕ) (x : LinearMap.ker (D m)) : d m x.val.val = 0 :=
    congrArg Subtype.val (LinearMap.mem_ker.mp x.property)
  constructor
  · exact ⟨{
      toFun := fun x => ⟨⟨x.val.val, forget 0 x⟩, x.val.property⟩
      invFun := fun y => ⟨⟨y.val.val, y.property⟩, LinearMap.mem_ker.mpr
        (Subtype.ext (LinearMap.mem_ker.mp y.val.property))⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }⟩
  intro n
  let B := (LinearMap.range (d n)).comap (LinearMap.ker (d (n+1))).subtype
  let T := (LinearMap.range (D n)).comap (LinearMap.ker (D (n+1))).subtype
  let inc : LinearMap.ker (D (n+1)) →ₗ[k] LinearMap.ker (d (n+1)) :=
    { toFun := fun x => ⟨x.val.val, forget _ x⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : LinearMap.ker (D (n+1)) →ₗ[k] cohomInvSub C d hd n :=
    (B.mkQ.comp inc).codRestrict _ (by
      intro x g
      apply congrArg B.mkQ
      exact Subtype.ext (x.val.property g))
  have hf : T ≤ LinearMap.ker f := by
    rintro x ⟨y, hy⟩
    apply LinearMap.mem_ker.mpr
    apply Subtype.ext
    apply (Submodule.Quotient.mk_eq_zero B).mpr
    exact ⟨y.val, congrArg Subtype.val hy⟩
  let F := T.liftQ f hf
  let a := (Fintype.card G : k)⁻¹
  have fixed (m : ℕ) (x : C m) : a • (∑ g : G, g • x) ∈ invSub k G (C m) := by
    intro h
    rw [smul_comm h a, Finset.smul_sum]
    simp only [← mul_smul]
    exact congrArg (a • ·) (Equiv.sum_comp (Equiv.mulLeft h) (fun g => g • x))
  refine ⟨LinearEquiv.ofBijective F ⟨?_, ?_⟩⟩
  · apply (injective_iff_map_eq_zero F).mpr
    intro q hq
    obtain ⟨x, rfl⟩ := T.mkQ_surjective q
    have hz : B.mkQ (inc x) = 0 := congrArg Subtype.val hq
    obtain ⟨y, hy⟩ := (Submodule.Quotient.mk_eq_zero B).mp hz
    change d n y = x.val.val at hy
    apply (Submodule.Quotient.mk_eq_zero T).mpr
    refine ⟨⟨_, fixed n y⟩, Subtype.ext ?_⟩
    change d n (a • ∑ g : G, g • y) = x.val.val
    rw [map_smul, map_sum]
    simp only [hd, hy, show ∀ g : G, g • x.val.val = x.val.val from x.val.property]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
  · intro q
    obtain ⟨x, hx⟩ := B.mkQ_surjective q.val
    let u : G → LinearMap.ker (d (n+1)) := fun g => ⟨g • x.val, by
      rw [LinearMap.mem_ker, hd, LinearMap.mem_ker.mp x.property, smul_zero]⟩
    have hu (g : G) : B.mkQ (u g) = q.val := by
      change cohomAction C d hd n g (B.mkQ x) = q.val
      rw [hx]
      exact q.property g
    let z := a • ∑ g : G, u g
    have hi : z.val ∈ invSub k G (C (n+1)) := by
      change (LinearMap.ker (d (n+1))).subtype z ∈ _
      unfold z
      rw [map_smul, map_sum]
      exact fixed _ x.val
    let w : LinearMap.ker (D (n+1)) :=
      ⟨⟨z.val, hi⟩, LinearMap.mem_ker.mpr (Subtype.ext (LinearMap.mem_ker.mp z.property))⟩
    refine ⟨T.mkQ w, Subtype.ext ?_⟩
    change B.mkQ z = q.val
    unfold z
    rw [map_smul, map_sum]
    simp only [hu]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hc, one_smul]
