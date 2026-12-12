import OMAStatements.S_mo_133437
import Mathlib

/-!
Use ultrafilter bind for the iterated membership condition. A finite large set would have finite large first projection, forcing the outer ultrafilter to be principal.
-/

theorem OMA.solution : type_of% @OMA.S_mo_133437.main := by
  intro ω ω' h _
  refine ⟨Ultrafilter.bind ω (fun k => Ultrafilter.map (Prod.mk k) ω'), fun _ => Iff.rfl, ?_⟩
  intro F hf hu
  change {k : ℕ | {n : ℕ | (k, n) ∈ F} ∈ ω'} ∈ ω at hu
  have hm : Prod.fst '' F ∈ ω := by
    apply Filter.mem_of_superset (f := ω.toFilter) hu
    intro k hk
    obtain ⟨n, hn⟩ := Filter.nonempty_of_mem (f := ω'.toFilter)
      (show {n : ℕ | (k, n) ∈ F} ∈ ω' from hk)
    exact ⟨(k, n), hn, rfl⟩
  obtain ⟨k, _, he⟩ := Ultrafilter.eq_pure_of_finite_mem (hf.image Prod.fst) hm
  apply h k
  rw [he]
  exact Set.mem_singleton k
