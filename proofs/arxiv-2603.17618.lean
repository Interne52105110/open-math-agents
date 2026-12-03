import OMAStatements.S_arxiv_2603_17618
import Mathlib

/-!
The maps ρ i are multiplicative into groups and jointly injective, so associativity transfers
from the groups. Right-solving e * q₀ = q₀ gives ρ i e = 1, hence e is a two-sided unit, and
left-solving x * y = e gives a two-sided inverse. Then build the group by a structure literal.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_17618.main := by
  intro Q I _ product leftDiv rightDiv K _ ρ mapProduct separates
  have hassoc : ∀ x y z, product (product x y) z = product x (product y z) := by
    intro x y z
    apply separates
    intro i
    simp only [mapProduct, mul_assoc]
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  obtain ⟨e, he⟩ := (rightDiv q₀).2 q₀
  have hρe : ∀ i, ρ i e = 1 := by
    intro i
    have h := congrArg (ρ i) he
    simp only [mapProduct] at h
    exact mul_eq_right.mp h
  have hinv : ∀ x, ∃ y, product x y = e := fun x => (leftDiv x).2 e
  let inv : Q → Q := fun x => Classical.choose (hinv x)
  have hinvspec : ∀ x, product x (inv x) = e := fun x => Classical.choose_spec (hinv x)
  have hρinv : ∀ i x, ρ i (inv x) = (ρ i x)⁻¹ := by
    intro i x
    have h := congrArg (ρ i) (hinvspec x)
    rw [mapProduct, hρe] at h
    exact (inv_eq_of_mul_eq_one_right h).symm
  let grp : Group Q :=
    { mul := product
      one := e
      inv := inv
      mul_assoc := hassoc
      one_mul := fun x => separates _ _ fun i => by
        change ρ i (product e x) = ρ i x
        rw [mapProduct, hρe, one_mul]
      mul_one := fun x => separates _ _ fun i => by
        change ρ i (product x e) = ρ i x
        rw [mapProduct, hρe, mul_one]
      inv_mul_cancel := fun x => separates _ _ fun i => by
        change ρ i (product (inv x) x) = ρ i e
        rw [mapProduct, hρe, hρinv, inv_mul_cancel] }
  exact ⟨hassoc, grp, fun _ _ => rfl⟩
