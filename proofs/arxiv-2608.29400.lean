import OMAStatements.S_arxiv_2608_29400
import Mathlib

/-!
In the unframed case the inequality reads `0 ≤ _` and carries no information. In the framed case
it says that the total dimension of the invariant family is at least the total dimension of the
ambient spaces; since each member is a subspace of a finite-dimensional space, this holds exactly
when every member is the whole space.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_29400.main := by
  intro ι E _ _ s t U V W
  intros
  constructor
  · intro h S hS hI i
    have h1 := h S true hS (fun _ => hI) (fun hf => absurd hf (by decide))
    have h2 : (∑ j, Module.finrank ℂ (U j)) ≤ ∑ j, Module.finrank ℂ (S j) := by
      simpa using h1
    have hle : ∀ j, Module.finrank ℂ (S j) ≤ Module.finrank ℂ (U j) := fun j =>
      Submodule.finrank_le (S j)
    by_contra hne
    have hlt : Module.finrank ℂ (S i) < Module.finrank ℂ (U i) :=
      Submodule.finrank_lt hne
    have hsum := Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ i, hlt⟩
    exact absurd h2 (not_le.mpr hsum)
  · intro h S framed hS hT hF
    cases framed with
    | false => simp
    | true =>
      have hS' := h S hS (hT rfl)
      have hfr : ∀ j, Module.finrank ℂ (S j) = Module.finrank ℂ (U j) := by
        intro j
        rw [hS' j]
        exact finrank_top ℂ (U j)
      have hsum : (∑ j, Module.finrank ℂ (S j)) = ∑ j, Module.finrank ℂ (U j) :=
        Finset.sum_congr rfl (fun j _ => hfr j)
      simp [hsum]
