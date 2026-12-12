import OMAStatements.S_mo_371827
import Mathlib

/-!
Select the even positions of a converging subsequence. The odd positions would force the same limit above the gap.
-/

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_371827.main := by
  intro X A hc r s hrs f hf
  obtain ⟨φ, g, hφ, hg⟩ := hc f hf
  refine ⟨Set.range (fun n => φ (2*n)), ?_⟩
  rintro ⟨x, hl, hu⟩
  have he : StrictMono (fun n : ℕ => 2*n) := by intro a b h; dsimp; omega
  have ho : StrictMono (fun n : ℕ => 2*n+1) := by intro a b h; dsimp; omega
  have h₁ : g x ≤ r := le_of_tendsto ((hg x).comp he.tendsto_atTop)
    (Eventually.of_forall fun n => hl _ ⟨n, rfl⟩)
  have h₂ : s ≤ g x := ge_of_tendsto ((hg x).comp ho.tendsto_atTop)
    (Eventually.of_forall fun n => hu _ (by
      rintro ⟨m, hm⟩
      have : 2*m = 2*n+1 := hφ.injective hm
      omega))
  exact hrs.not_ge (h₂.trans h₁)
