import OMAStatements.S_mo_304997
import Mathlib

/-!
Evaluation at the identity determines each inner function by surjectivity.
For the inverse, lift the inner argument to P. The preimage transformation
law makes evaluation independent of the lift.
-/

open OMA.S_mo_304997 in
theorem OMA.solution : type_of% @OMA.S_mo_304997.main := by
  intro G M _ _ P π H k V _ _ _ σ hπ hσ _
  let T : IndRep G P k (IndRep M H k V σ) (infIndAction P π H k V σ) →ₗ[k]
      PreimageIndRep G M P π H k V σ :=
    { toFun := fun f => ⟨fun g => (f.val g).val 1, by
        intro p hp g
        dsimp only
        rw [f.property p g]
        change (f.val g).val (1 * π p) = _
        simpa using (f.val g).property (⟨π p, hp⟩ : H) 1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective T := by
    intro f f' e
    apply Subtype.ext
    funext g
    apply Subtype.ext
    funext m
    obtain ⟨p, rfl⟩ := hπ m
    have eq := congrArg (fun u : PreimageIndRep G M P π H k V σ => u.val (p.val * g)) e
    change (f.val (p.val * g)).val 1 = (f'.val (p.val * g)).val 1 at eq
    rw [f.property p g, f'.property p g] at eq
    change (f.val g).val (1 * π p) = (f'.val g).val (1 * π p) at eq
    rwa [one_mul] at eq
  have sur : Function.Surjective T := by
    intro F
    choose l hl using hπ
    have aux (a b : P) (h : π a = π b) (g : G) : F.val (a.val * g) = F.val (b.val * g) := by
      have he : π (a * b⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
      have hm : π (a * b⁻¹) ∈ H := he.symm ▸ H.one_mem
      have hh := F.property (a * b⁻¹) hm (b.val * g)
      rw [show (⟨π (a * b⁻¹), hm⟩ : H) = 1 from Subtype.ext he, hσ] at hh
      simpa [mul_assoc] using hh
    let u : G → IndRep M H k V σ := fun g =>
      ⟨fun m => F.val ((l m).val * g), by
        intro h m
        dsimp only
        rw [aux _ (l h.val * l m) (by rw [hl, map_mul, hl, hl]), Subgroup.coe_mul,
          mul_assoc, F.property (l h.val) (by rw [hl]; exact h.property)]
        rw [show (⟨π (l h.val), by rw [hl]; exact h.property⟩ : H) = h from Subtype.ext (hl _)]⟩
    refine ⟨⟨u, ?_⟩, ?_⟩
    · intro p g
      apply Subtype.ext
      funext m
      change F.val ((l m).val * (p.val * g)) = F.val ((l (m * π p)).val * g)
      rw [← mul_assoc]
      exact aux (l m * p) _ (by rw [map_mul, hl, hl]) g
    · apply Subtype.ext
      funext g
      change F.val ((l 1).val * g) = F.val g
      rw [aux _ 1 (by rw [hl, map_one]), Subgroup.coe_one, one_mul]
  exact ⟨LinearEquiv.ofBijective T ⟨inj, sur⟩, fun _ _ => rfl, fun _ _ _ => rfl⟩
