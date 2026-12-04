import OMAStatements.S_mo_220736
import Mathlib

/-!
Membership in the filter gives `Explains` directly. Conversely, every multiplicity `m r` with `m r ≠ 0`
belongs to a trip, which occupies some edge `a` at some slice `i`; then `m r ≤ n i a ≤ bound n`, so `m`
is the image of a function into `Fin (bound n + 1)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_220736.main := by
  intro v e t s d n m
  unfold OMA.S_mo_220736.generate
  constructor
  · intro h
    exact (Finset.mem_filter.1 h).2
  · intro h
    have h' := h
    unfold OMA.S_mo_220736.Explains at h'
    obtain ⟨hA, hB⟩ := h'
    have hlt : ∀ r, m r < OMA.S_mo_220736.bound n + 1 := by
      intro r
      by_cases hne : m r = 0
      · omega
      · have htrip := hA r hne
        unfold OMA.S_mo_220736.Trip at htrip
        obtain ⟨⟨i, hi⟩, -, -⟩ := htrip
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hi
        have h1 := Finset.single_le_sum
          (f := fun r' : OMA.S_mo_220736.Trace e t => if r' i = some a then m r' else 0)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
        beta_reduce at h1
        rw [if_pos ha, hB i a] at h1
        have h2 : n i a ≤ ∑ a', n i a' :=
          Finset.single_le_sum (f := n i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
        have h3 : ∑ a', n i a' ≤ OMA.S_mo_220736.bound n :=
          Finset.single_le_sum (f := fun i' => ∑ a', n i' a') (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)
        omega
    exact Finset.mem_filter.2
      ⟨Finset.mem_image.2 ⟨fun r => ⟨m r, hlt r⟩, Finset.mem_univ _, rfl⟩, h⟩
