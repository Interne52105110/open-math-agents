import OMAStatements.S_mo_317039
import Mathlib

/-!
Use the Hilbert cube embedding and compactness of closed sets in the product.
-/

theorem OMA.solution : type_of% @OMA.S_mo_317039.main := by
  intro X _ _
  obtain ⟨f, hf⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := X)
  exact ⟨f, hf, isClosed_closure.isCompact⟩
