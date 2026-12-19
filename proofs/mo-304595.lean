import OMAStatements.S_mo_304595
import Mathlib

/-!
Each coordinate of f is a map from a simply connected, locally path connected space to the
punctured plane, so it lifts through the covering map exp (`isCoveringMapOn_exp`). The lifted
map lands in the affine arrangement complement, since exp z = exp w iff z - w is in 2 pi i Z
and exp (z + w) = 1 iff z + w is in 2 pi i Z. Contract the lift there by hypothesis and push the
homotopy down with exp coordinatewise; the same two facts keep it in the toric complement.
-/

theorem OMA.solution : type_of% @OMA.S_mo_304595.main := by
  intro n hyp A _ _ _ f hf hs
  have hsa : ∀ a, (∀ i, f a i ≠ 0) ∧ ∀ i j, i ≠ j → f a i ≠ f a j ∧ f a i * f a j ≠ 1 := hs
  obtain ⟨a₀⟩ := (PathConnectedSpace.nonempty : Nonempty A)
  have hlift : ∀ i, ∃ g : C(A, ℂ), Complex.exp ∘ g = fun a => f a i := by
    intro i
    obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
      ⟨fun a => f a i, (continuous_apply i).comp hf⟩ (a₀ := a₀)
      (e₀ := Complex.log (f a₀ i)) (Complex.exp_log ((hsa a₀).1 i)) (fun a => (hsa a).1 i)
    exact ⟨F, hF⟩
  choose g hg using hlift
  have hGcont : Continuous (fun a i => g i a) := continuous_pi fun i => (g i).continuous
  have hGaff : ∀ a, OMA.S_mo_304595.affine n (fun i => g i a) := by
    intro a i j hij m
    have ei : Complex.exp (g i a) = f a i := congrFun (hg i) a
    have ej : Complex.exp (g j a) = f a j := congrFun (hg j) a
    refine ⟨?_, ?_⟩
    · intro h
      apply ((hsa a).2 i j hij).1
      rw [← ei, ← ej]
      exact Complex.exp_eq_exp_iff_exists_int.mpr ⟨m, h⟩
    · intro h
      apply ((hsa a).2 i j hij).2
      rw [← ei, ← ej, ← Complex.exp_add]
      exact Complex.exp_eq_one_iff.mpr ⟨m, h⟩
  obtain ⟨H, c, hH, h0, h1, hHs⟩ := hyp A (fun a i => g i a) hGcont hGaff
  refine ⟨fun p i => Complex.exp (H p i), fun i => Complex.exp (c i), ?_, ?_, ?_, ?_⟩
  · exact continuous_pi fun i => Complex.continuous_exp.comp ((continuous_apply i).comp hH)
  · intro x
    funext i
    show Complex.exp (H (0, x) i) = f x i
    rw [h0]
    exact congrFun (hg i) x
  · intro x
    funext i
    show Complex.exp (H (1, x) i) = Complex.exp (c i)
    rw [h1]
  · intro p
    have hp : ∀ i j, i ≠ j → ∀ m : ℤ, H p i ≠ H p j + m * (2 * Real.pi * Complex.I) ∧
        H p i + H p j ≠ m * (2 * Real.pi * Complex.I) := hHs p
    unfold OMA.S_mo_304595.toric
    refine ⟨fun i => Complex.exp_ne_zero _, fun i j hij => ⟨?_, ?_⟩⟩
    · intro h
      have h' : Complex.exp (H p i) = Complex.exp (H p j) := h
      obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h'
      exact (hp i j hij m).1 hm
    · intro h
      have h' : Complex.exp (H p i) * Complex.exp (H p j) = 1 := h
      rw [← Complex.exp_add] at h'
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h'
      exact (hp i j hij m).2 hm
