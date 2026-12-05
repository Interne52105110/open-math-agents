import OMAStatements.S_mo_128822
import Mathlib

/-!
Split the sum over `P i j` along the orbits of the free action. Each orbit is the image of the
injective map `g ↦ g • p₀`, and `w` is constant on it, so its contribution is `card G * w p₀`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_128822.main := by
  intro G I _ _ A P _ _ w hA hfree hw i j
  classical
  rw [hA i j]
  let q : P i j → MulAction.orbitRel.Quotient G (P i j) := fun p => Quotient.mk'' p
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image q)
    (g := q) (fun x _ => Finset.mem_image_of_mem q (Finset.mem_univ x)) (w i j)]
  apply Finset.dvd_sum
  intro ω hω
  obtain ⟨p₀, -, rfl⟩ := Finset.mem_image.1 hω
  have key : ∀ s : Finset (P i j), (∀ p, p ∈ s ↔ q p = q p₀) →
      (Fintype.card G : ℤ) ∣ ∑ x ∈ s, w i j x := by
    intro s hs
    have hs' : s = Finset.univ.image (fun g : G => g • p₀) := by
      ext p
      rw [hs p, Finset.mem_image]
      constructor
      · intro h
        obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 (Quotient.eq''.1 h))
        exact ⟨g, Finset.mem_univ _, hg⟩
      · rintro ⟨g, -, rfl⟩
        exact Quotient.eq''.2 (MulAction.orbitRel_apply.2 (MulAction.mem_orbit _ _))
    subst hs'
    rw [Finset.sum_image (fun a _ b _ h => hfree i j p₀ h)]
    simp only [hw]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact dvd_mul_right _ _
  exact key _ (fun p => by simp)
