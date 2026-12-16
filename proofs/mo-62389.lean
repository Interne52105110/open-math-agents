import OMAStatements.S_mo_62389
import Mathlib

/-!
For the longitude filling the total exponent descends to an integer character.
Map its generator to the quaternion i and use the same character along the
fixed imaginary axis. A coboundary has zero component on this axis.
-/

open scoped Quaternion in
open OMA.S_mo_62389 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_62389.main) := by
  intro H
  have unit (q : Quaternion ℝ) (hs : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1) : q ∈ SU2 := by
    have hq : Quaternion.normSq q = 1 := (Quaternion.normSq_def' q).trans hs
    constructor
    · rw [Quaternion.star_mul_self, hq, Quaternion.coe_one]
    · rw [Quaternion.self_mul_star, hq, Quaternion.coe_one]
  let I : SU2 := ⟨⟨0, 1, 0, 0⟩, unit _ (by norm_num)⟩
  let J : SU2 := ⟨⟨0, 0, 1, 0⟩, unit _ (by norm_num)⟩
  let f : Bool → Multiplicative ℤ := fun _ => Multiplicative.ofAdd 1
  have rel : ∀ r ∈ fillingRelators 0 1, FreeGroup.lift f r = 1 := by
    intro r hr
    simp only [fillingRelators, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · simp [knotRelator, meridianWord, secondWord, f]
    · simp [longitudeWord, meridianWord, secondWord, f, pow_two]
  let d := PresentedGroup.toGroup rel
  let n (g : FillingGroup 0 1) := (d g).toAdd
  have add (g h : FillingGroup 0 1) : n (g * h) = n g + n h := by
    unfold n
    rw [map_mul]
    rfl
  let ρ : FillingGroup 0 1 →* SU2 :=
    { toFun := fun g => I ^ n g
      map_one' := by simp [n]
      map_mul' := by intro g h; rw [add, zpow_add] }
  let a : FillingGroup 0 1 := PresentedGroup.of false
  have ha : n a = 1 := by unfold n d a; rw [PresentedGroup.toGroup.of]; rfl
  have ra : ρ a = I := by change I ^ n a = I; rw [ha, zpow_one]
  have nc : ρ a * J ≠ J * ρ a := by
    rw [ra]
    intro he
    have := congrArg (fun u : SU2 => u.val.imK) he
    change (I.val * J.val : Quaternion ℝ).imK = (J.val * I.val : Quaternion ℝ).imK at this
    rw [Quaternion.imK_mul, Quaternion.imK_mul] at this
    norm_num [I, J] at this
  let c (g : FillingGroup 0 1) := n g • I.val
  have coc (g h : FillingGroup 0 1) : c (g * h) = c g + adjoint (ρ g) (c h) := by
    have comm : ρ g * I = I * ρ g := ((Commute.refl I).zpow_left (n g)).eq
    have e : (ρ g).val * I.val * ((ρ g)⁻¹).val = I.val :=
      congrArg Subtype.val (show ρ g * I * (ρ g)⁻¹ = I by rw [comm, mul_inv_cancel_right])
    unfold c adjoint
    rw [add, add_smul, mul_smul_comm, smul_mul_assoc, e]
  obtain ⟨v, _, hv⟩ := H 0 1 ⟨0, 1, by norm_num⟩ ρ ⟨a, J, nc⟩ c (by intro g; unfold c; rw [Quaternion.re_smul]; exact smul_zero _) coc
  have bad := congrArg (fun x : Quaternion ℝ => x.imI) (hv a)
  rw [ra] at bad
  change (n a • I.val : Quaternion ℝ).imI = (I.val * v * star I.val - v : Quaternion ℝ).imI at bad
  rw [ha, one_smul, Quaternion.imI_sub, Quaternion.imI_mul, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star,
    Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] at bad
  norm_num [I] at bad
