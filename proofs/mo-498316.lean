import OMAStatements.S_mo_498316
import Mathlib

/-!
The set of kernels with values in `[-1, 1]` is a product of compact intervals, hence compact for the
product topology (Tychonoff). A family of closed sets whose finite subfamilies all meet a compact set
has a common point in that compact set.
-/

theorem OMA.solution : type_of% @OMA.S_mo_498316.main := by
  intro α ι C hC hfin
  have hset : {K : α × α → ℝ | ∀ p, K p ∈ Set.Icc (-1 : ℝ) 1} =
      Set.pi Set.univ (fun _ : α × α => Set.Icc (-1 : ℝ) 1) := by
    ext K
    exact ⟨fun h p _ => h p, fun h p => h p (Set.mem_univ p)⟩
  have hK : IsCompact {K : α × α → ℝ | ∀ p, K p ∈ Set.Icc (-1 : ℝ) 1} := by
    rw [hset]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨K, hK1, hK2⟩ := hK.inter_iInter_nonempty C hC hfin
  exact ⟨K, hK1, fun i => Set.mem_iInter.mp hK2 i⟩
