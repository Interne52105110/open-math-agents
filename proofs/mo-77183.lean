import OMAStatements.S_mo_77183
import Mathlib

/-!
Allocate D copies of the source value for each edge, with depths
starting one above the source and capped at the destination.
Every intermediate depth is represented, so consecutive layers
can be joined whenever the target permits the incoming value.
-/

theorem OMA.solution : type_of% @OMA.S_mo_77183.main := by
  intro V _ _ E d D v he hd
  let W := V ⊕ (↥E × Fin D)
  let r : W → ℕ := Sum.elim d (fun p => min (d p.1.val.1 + p.2.val + 1) (d p.1.val.2))
  let w : W → Bool := Sum.elim v (fun p => v p.1.val.1)
  let R (a b : W) := r b = r a + 1 ∧ ((∃ x : V, Sum.inl x = b) ∨ w b = w a)
  have prev (e : ↥E) (n : ℕ) (lo : d e.val.1 ≤ n) (hi : n < d e.val.2) :
      ∃ a : W, r a = n ∧ w a = v e.val.1 := by
    by_cases h : d e.val.1 = n
    · exact ⟨Sum.inl e.val.1, h, rfl⟩
    have := hd e.val.2
    let i : Fin D := ⟨n - d e.val.1 - 1, by omega⟩
    refine ⟨Sum.inr (e,i), ?_, rfl⟩
    change min (d e.val.1 + (n - d e.val.1 - 1) + 1) (d e.val.2) = n
    omega
  refine ⟨W, inferInstance, R, r, w, Sum.inl, Sum.inl_injective, fun _ => ⟨rfl,rfl⟩,
    ?_, fun _ _ h => h.1, ?_, ?_, ?_⟩
  · rintro (x | ⟨e,i⟩)
    · exact hd x
    · exact (min_le_right _ _).trans (hd e.val.2)
  · intro e h
    have ht := he e h
    obtain ⟨a,ha,hv⟩ := prev ⟨e,h⟩ (d e.2 - 1) (by dsimp; omega) (by dsimp; omega)
    exact ⟨a, ⟨show d e.2 = r a + 1 by omega, Or.inl ⟨e.2,rfl⟩⟩, hv⟩
  · intro b h
    refine ⟨?_, ?_⟩
    · cases b with
      | inl x => exact (h x rfl).elim
      | inr p =>
        have ht := he _ p.1.property
        let n := min (d p.1.val.1 + p.2.val + 1) (d p.1.val.2)
        have h₁ : d p.1.val.1 < n := lt_min (by omega) ht
        have h₂ : n ≤ d p.1.val.2 := min_le_right _ _
        obtain ⟨a,ha,hv⟩ := prev p.1 (n-1) (by omega) (by omega)
        exact ⟨a, show n = r a + 1 by omega, Or.inr hv.symm⟩
    · rintro a ⟨_, (⟨x,hx⟩ | hw)⟩
      · exact (h x hx).elim
      · exact hw
  · simp [W]
