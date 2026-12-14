import OMAStatements.S_mo_472212
import Mathlib

/-!
Right multiplication by the inverse gives an action of the normalizer.
An equivariant permutation is determined by the image of the identity coset,
whose stabilizer must still be H. The kernel is exactly H.
-/

open OMA.S_mo_472212 in
theorem OMA.solution : type_of% @OMA.S_mo_472212.main := by
  intro G _ H
  let N := Subgroup.normalizer (H : Set G)
  let q : G → G ⧸ H := QuotientGroup.mk
  let R (a : N) : G ⧸ H → G ⧸ H := fun x =>
    (⟨MulOpposite.op (a.val⁻¹), N.inv_mem a.property⟩ : N.op) • x
  have act (a : N) (g : G) : R a (q g) = q (g * a.val⁻¹) := rfl
  have unit : R 1 = id := by
    funext x
    induction x using QuotientGroup.induction_on with
    | _ g => change R 1 (q g) = q g; simp [act]
  have comp (a b : N) (x : G ⧸ H) : R (a*b) x = R a (R b x) := by
    induction x using QuotientGroup.induction_on with
    | _ g =>
      change R (a*b) (q g) = R a (R b (q g))
      simp [act, mul_assoc]
  let φ : N →* equivAut G H :=
    { toFun := fun a => ⟨{
        toFun := R a
        invFun := R a⁻¹
        left_inv := fun x => by rw [← comp, inv_mul_cancel, unit]; rfl
        right_inv := fun x => by rw [← comp, mul_inv_cancel, unit]; rfl }, by
          intro g x
          induction x using QuotientGroup.induction_on with
          | _ y =>
            change q (g * y * a.val⁻¹) = q (g * (y * a.val⁻¹))
            rw [mul_assoc]⟩
      map_one' := Subtype.ext (Equiv.ext fun x => congrFun unit x)
      map_mul' := fun a b => Subtype.ext (Equiv.ext (comp a b)) }
  have uniq (a b : equivAut G H) (h : a.val (q 1) = b.val (q 1)) : a = b := by
    apply Subtype.ext
    apply Equiv.ext
    intro x
    induction x using QuotientGroup.induction_on with
    | _ y =>
      have e : q y = y • q 1 := congrArg q (mul_one y).symm
      change a.val (q y) = b.val (q y)
      rw [e, a.property, b.property, h]
  have ev (a : N) : (φ a).val (q 1) = q a.val⁻¹ := by
    change q (1 * a.val⁻¹) = _
    rw [one_mul]
  have sur : Function.Surjective φ := by
    intro σ
    obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective (σ.val (q 1))
    change q a = σ.val (q 1) at ha
    have mem : a ∈ N := by
      apply Subgroup.mem_normalizer_iff''.mpr
      intro g
      have e : q 1 = g • q 1 ↔ q a = g • q a := by
        rw [ha, ← σ.property, σ.val.injective.eq_iff]
      change q 1 = q (g * 1) ↔ q a = q (g * a) at e
      simpa only [q, QuotientGroup.eq, inv_one, one_mul, mul_one, mul_assoc] using e
    refine ⟨(⟨a, mem⟩ : N)⁻¹, uniq _ _ ?_⟩
    rw [ev, Subgroup.coe_inv, inv_inv, ha]
  have ker : φ.ker = H.subgroupOf N := by
    ext a
    change φ a = 1 ↔ a.val ∈ H
    have e : (φ a).val (q 1) = q 1 ↔ a.val ∈ H := by
      rw [ev]
      simp only [q, QuotientGroup.eq, inv_inv, mul_one]
    exact ⟨fun h => e.mp (by rw [h]; rfl), fun h => uniq _ _ (e.mpr h)⟩
  let _ : (H.subgroupOf N).Normal := Subgroup.normal_in_normalizer
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective φ sur).symm.trans
    (QuotientGroup.quotientMulEquivOfEq ker)⟩
