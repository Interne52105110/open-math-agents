import OMAStatements.S_arxiv_2409_17009
import Mathlib

/-!
The map γ ↦ zPower m γ is injective, so the set of γ with zPower m γ outside I is finite;
it contains 0 when m is outside I, hence has a largest element. A socle monomial m is the last
standard monomial on its own z-ray (as mulVar m 2 = zPower m 1 lies in the upper set I). Conversely
the last standard monomial m on a z-ray has mulVar m 2 in I by maximality, and strong stability
then puts mulVar m 0 and mulVar m 1 in I as well.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2409_17009.main := by
  intro I hfin hI hstab
  have hz0 : ∀ m, OMA.S_arxiv_2409_17009.zPower m 0 = m := by
    intro m
    simp [OMA.S_arxiv_2409_17009.zPower]
  have hzz : ∀ m γ, OMA.S_arxiv_2409_17009.zPower (OMA.S_arxiv_2409_17009.zPower m γ) 1
      = OMA.S_arxiv_2409_17009.zPower m (γ + 1) := by
    intro m γ
    simp only [OMA.S_arxiv_2409_17009.zPower, Pi.single_add, add_assoc]
  have hmono : ∀ m γ δ, γ ≤ δ →
      OMA.S_arxiv_2409_17009.zPower m γ ≤ OMA.S_arxiv_2409_17009.zPower m δ := by
    intro m γ δ h
    exact add_le_add le_rfl (Pi.single_le_single.2 h)
  have hinj : ∀ m, Function.Injective (OMA.S_arxiv_2409_17009.zPower m) := by
    intro m a b h
    have h2 := congrFun h 2
    simpa [OMA.S_arxiv_2409_17009.zPower] using h2
  have hmax : ∀ m ∉ I, ∃ γ : ℕ, OMA.S_arxiv_2409_17009.zPower m γ ∉ I ∧
      (∀ δ, OMA.S_arxiv_2409_17009.zPower m δ ∉ I → δ ≤ γ) := by
    intro m hm
    have hS : ((OMA.S_arxiv_2409_17009.zPower m) ⁻¹' Iᶜ).Finite :=
      hfin.preimage (hinj m).injOn
    have h0 : (0 : ℕ) ∈ (OMA.S_arxiv_2409_17009.zPower m) ⁻¹' Iᶜ := by
      show OMA.S_arxiv_2409_17009.zPower m 0 ∉ I
      rw [hz0]
      exact hm
    obtain ⟨γ, hγ, hmaxγ⟩ := Set.exists_max_image _ (fun x => x) hS ⟨0, h0⟩
    exact ⟨γ, hγ, fun δ hδ => hmaxγ δ hδ⟩
  refine ⟨hmax, fun m => ⟨?_, ?_⟩⟩
  · rintro ⟨hm, hmul⟩
    refine ⟨m, 0, hm, hz0 m, hm, ?_⟩
    intro δ hδ
    by_contra hpos
    exact hδ (hI (hmono m 1 δ (by omega)) (hmul 2))
  · rintro ⟨m', γ, -, rfl, hm, hle⟩
    have h2 : OMA.S_arxiv_2409_17009.mulVar (OMA.S_arxiv_2409_17009.zPower m' γ) 2 ∈ I := by
      by_contra h
      have := hle (γ + 1) (by rw [← hzz]; exact h)
      omega
    refine ⟨hm, fun i => ?_⟩
    fin_cases i
    · exact hstab _ _ _ (by decide) h2
    · exact hstab _ _ _ (by decide) h2
    · exact h2
