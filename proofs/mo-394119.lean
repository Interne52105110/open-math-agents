import OMAStatements.S_mo_394119
import Mathlib

/-!
A section is determined by its coefficient at zero, since the two
vanishing conditions cover all other indices. At index minus one
the second chart component misses the prescribed nonzero coefficient.
-/

open OMA.S_mo_394119 in
theorem OMA.solution : type_of% @OMA.S_mo_394119.main := by
  have hp (A : Type) [Zero A] : Function.Bijective (pull (A := A)) := by
    constructor
    · intro a b h
      simpa [pull] using congrArg (fun s : PSections A => s.left 0) h
    · rintro ⟨l, r, hn, hpos, he⟩
      have hl : (fun j : ℤ => if j = 0 then l 0 else 0) = l := by
        funext j
        split
        · subst j
          rfl
        · rcases lt_or_gt_of_ne ‹j ≠ 0› with hj | hj
          · exact (hn j hj).symm
          · exact ((he j).trans (hpos j hj)).symm
      have hr := hl.trans (funext he)
      exact ⟨l 0, by unfold pull; congr 1⟩
  have ht (A : Type) [Zero A] : Function.Bijective (twice (A := A)) :=
    (hp (PSections A)).comp (hp A)
  refine ⟨⟨?_⟩, by decide, hp, ht, ?_⟩
  · norm_num [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, isUnit_iff_ne_zero]
  · rintro ⟨u, v, h⟩
    have e := congrArg Prod.snd ((ht (ℚ × ℚ)).1 (h (-1)))
    norm_num [infinityChart, finiteChart, eta] at e
