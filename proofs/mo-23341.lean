import OMAStatements.S_mo_23341
import Mathlib

/-!
On the trivial group the trivial character has rank one. Both constituent ranks
are positive, so their sum cannot be at most one.
-/

open OMA.S_mo_23341 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_23341.main) := by
  classical
  intro h
  have hc : IsIrredChar 1 (fun _ : Unit => (1 : ℂ)) := by
    refine ⟨by decide, ⟨Representation.trivial ℂ Unit (Fin 1 → ℂ), ?_⟩, ?_⟩
    · funext x
      obtain rfl : x = 1 := Subsingleton.elim _ _
      change LinearMap.trace ℂ (Fin 1 → ℂ) LinearMap.id = 1
      simp [LinearMap.trace_id]
    · simp
  have pos (G : Type) [Group G] [Finite G] (d : ℕ) (hd : IsDegree G d) :
      0 < degreeRank G d := by
    apply Finset.card_pos.mpr
    exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self d), hd⟩⟩
  have hx : InX Unit := by
    intro family hb _
    rwa [show (⊤ : Subgroup Unit) = ⊥ from Subsingleton.elim _ _]
  obtain ⟨H, _, _, _, ψ, _, a, b, ha, hb, hi⟩ := h Unit hx 1 _ hc
  obtain ⟨θ, hθ, _⟩ := ha.1
  obtain ⟨η, hη, _⟩ := hb.1
  have ha' := pos H a ⟨θ, hθ⟩
  have hb' := pos Unit b ⟨η, hη⟩
  have hz : ¬ IsDegree Unit 0 := fun ⟨_, hχ⟩ => (Nat.lt_irrefl 0) hχ.1
  have hr : degreeRank Unit 1 = 1 := by
    have ho : IsDegree Unit 1 := ⟨_, hc⟩
    unfold degreeRank
    apply Finset.card_eq_one.mpr
    refine ⟨1, ?_⟩
    ext x
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hx', hd⟩
      have : x ≠ 0 := by rintro rfl; exact hz hd
      omega
    · rintro rfl
      exact ⟨by decide, ho⟩
  omega

