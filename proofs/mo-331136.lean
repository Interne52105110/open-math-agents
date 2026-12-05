import OMAStatements.S_mo_331136
import Mathlib

/-!
The first part is a finite check. For the second part, rel is everything: the coordinate swap of
V realises the transposition (0 1) of the three points and the shear w ↦ (w 0, w 0 + w 1)
realises the transposition (0 2); the differences u - u∘e for these two transpositions span the
sum-zero vectors. So the quotient is zero and cannot be isomorphic to ℚ.
-/

open OMA.S_mo_331136 in
theorem OMA.solution : type_of% @OMA.S_mo_331136.main := by
  refine ⟨⟨?_, by decide +kernel⟩, ?_⟩
  · have h : ∀ a b : Fin 3, point a = point b → a = b := by decide +kernel
    exact h
  have hSt : ∀ x : Fin 3 → ℚ, x ∈ St ↔ x 0 + x 1 + x 2 = 0 := by
    intro x
    unfold St
    rw [LinearMap.mem_ker, LinearMap.sum_apply, Fin.sum_univ_three]
    exact Iff.rfl
  have hgen : ∀ (g : V ≃ₗ[ZMod 2] V) (e : Equiv.Perm (Fin 3)), (∀ i, g (point i) = point (e i)) →
      ∀ (u : St) (hv : (fun i => u.val (e i)) ∈ St), u - ⟨fun i => u.val (e i), hv⟩ ∈ rel :=
    fun g e hg u hv => Submodule.subset_span ⟨g, e, u, ⟨_, hv⟩, hg, fun _ => rfl, rfl⟩
  have ex₁ : ∃ g : V ≃ₗ[ZMod 2] V, ∀ i, g (point i) = point (Equiv.swap (0 : Fin 3) 1 i) :=
    ⟨{ toFun := fun w => ![w 1, w 0]
       invFun := fun w => ![w 1, w 0]
       map_add' := by decide +kernel
       map_smul' := by decide +kernel
       left_inv := fun x => by revert x; decide +kernel
       right_inv := fun x => by revert x; decide +kernel }, by decide +kernel⟩
  have ex₂ : ∃ g : V ≃ₗ[ZMod 2] V, ∀ i, g (point i) = point (Equiv.swap (0 : Fin 3) 2 i) :=
    ⟨{ toFun := fun w => ![w 0, w 0 + w 1]
       invFun := fun w => ![w 0, w 0 + w 1]
       map_add' := by decide +kernel
       map_smul' := by decide +kernel
       left_inv := fun x => by revert x; decide +kernel
       right_inv := fun x => by revert x; decide +kernel }, by decide +kernel⟩
  obtain ⟨g₁, h₁⟩ := ex₁
  obtain ⟨g₂, h₂⟩ := ex₂
  have hall : ∀ d : St, d ∈ rel := by
    intro d
    obtain ⟨x, hx⟩ := d
    have hx' := (hSt x).1 hx
    have hu₁ : ![-(x 1) / 2, x 1 / 2, 0] ∈ St :=
      (hSt _).2 (by show -(x 1) / 2 + x 1 / 2 + 0 = 0; ring)
    have hv₁ : (fun i => (![-(x 1) / 2, x 1 / 2, 0] : Fin 3 → ℚ) (Equiv.swap (0 : Fin 3) 1 i)) ∈ St :=
      (hSt _).2 (by show x 1 / 2 + -(x 1) / 2 + 0 = 0; ring)
    have hu₂ : ![(x 0 + x 1) / 2, 0, -(x 0 + x 1) / 2] ∈ St :=
      (hSt _).2 (by show (x 0 + x 1) / 2 + 0 + -(x 0 + x 1) / 2 = 0; ring)
    have hv₂ : (fun i => (![(x 0 + x 1) / 2, 0, -(x 0 + x 1) / 2] : Fin 3 → ℚ)
        (Equiv.swap (0 : Fin 3) 2 i)) ∈ St :=
      (hSt _).2 (by show -(x 0 + x 1) / 2 + 0 + (x 0 + x 1) / 2 = 0; ring)
    have key : (⟨x, hx⟩ : St) = ((⟨_, hu₁⟩ : St) - ⟨_, hv₁⟩) + ((⟨_, hu₂⟩ : St) - ⟨_, hv₂⟩) := by
      apply Subtype.ext
      funext i
      fin_cases i
      · show x 0 = (-(x 1) / 2 - x 1 / 2) + ((x 0 + x 1) / 2 - -(x 0 + x 1) / 2)
        ring
      · show x 1 = (x 1 / 2 - -(x 1) / 2) + (0 - 0)
        ring
      · show x 2 = (0 - 0) + (-(x 0 + x 1) / 2 - (x 0 + x 1) / 2)
        linarith
    rw [key]
    exact Submodule.add_mem _ (hgen g₁ _ h₁ ⟨_, hu₁⟩ hv₁) (hgen g₂ _ h₂ ⟨_, hu₂⟩ hv₂)
  rintro ⟨φ⟩
  have h0 : ∀ q : St ⧸ rel, q = 0 := by
    intro q
    obtain ⟨d, rfl⟩ := Submodule.Quotient.mk_surjective rel q
    exact (Submodule.Quotient.mk_eq_zero rel).2 (hall d)
  have h1 := φ.apply_symm_apply 1
  rw [h0 (φ.symm 1), map_zero] at h1
  exact zero_ne_one h1
