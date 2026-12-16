import OMAStatements.S_mo_427064
import Mathlib

/-!
Use the asserted admissibility of the geodesic rule in dimension one.
The zero rule in all other dimensions forces a conflicting scalar.
-/

open scoped Matrix.Norms.Elementwise in
open OMA.S_mo_427064 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427064.main) := by
  rintro ⟨hg, hu⟩
  let S : (n : ℕ) → Rule n := fun n => if n = 1 then geodesic else fun _ => (0, 0)
  have hs : ∀ n, Admissible (S n) := by
    intro n
    unfold S
    split
    · exact hg n
    · refine ⟨contDiffOn_const, ?_, ?_⟩
      · intros
        ext <;> simp [push, eval]
      · intros
        simp
  obtain ⟨c, hc⟩ := hu S hs
  have hv (n : ℕ) : Valid ((1, 0) : Jet n) :=
    ⟨Matrix.transpose_one, by simp, fun _ _ _ => rfl⟩
  have h1 := congrArg (fun z => z.1 0) (hc 1 (1, 0) (hv 1) 1)
  have h2 := congrArg (fun z => z.1 0) (hc 2 (1, 0) (hv 2) 1)
  simp [S, geodesic] at h1 h2
  linarith
