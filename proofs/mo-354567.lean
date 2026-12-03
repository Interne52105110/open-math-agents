import OMAStatements.S_mo_354567
import Mathlib

/-!
Since U contains no finite set, it contains every cofinite set, so U is finer than atTop.
Hence every dominating family is U-dominating, and every U-dominating family is unbounded
(dominate g + 1 along U). The infima of the cardinal sets then compare by inclusion.
-/

theorem OMA.solution : type_of% @OMA.S_mo_354567.main := by
  intro U hfin
  have hle : (U : Filter ℕ) ≤ Filter.atTop := by
    intro s hs
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.1 hs
    rw [Ultrafilter.mem_coe, ← Ultrafilter.compl_notMem_iff]
    intro hc
    apply hfin (Finset.range N)
    refine (U : Filter ℕ).mem_of_superset hc (fun n hn => ?_)
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra h'
    exact hn (hN n (by omega))
  unfold OMA.S_mo_354567.b OMA.S_mo_354567.cofGerm OMA.S_mo_354567.d
  constructor
  · refine csInf_le_csInf (OrderBot.bddBelow _)
      ⟨_, Set.univ, fun g => ⟨g, Set.mem_univ _, Filter.EventuallyLE.refl _ _⟩, rfl⟩ ?_
    rintro c ⟨F, hF, rfl⟩
    refine ⟨F, fun g => ?_, rfl⟩
    obtain ⟨f, hf, hA⟩ := hF (fun n => g n + 1)
    refine ⟨f, hf, fun hB => ?_⟩
    obtain ⟨n, h1, h2⟩ := (hA.and (hB.filter_mono hle)).exists
    have h3 : g n + 1 ≤ f n := h1
    omega
  · refine csInf_le_csInf (OrderBot.bddBelow _)
      ⟨_, Set.univ, fun g => ⟨g, Set.mem_univ _, Filter.EventuallyLE.refl _ _⟩, rfl⟩ ?_
    rintro c ⟨F, hF, rfl⟩
    refine ⟨F, fun g => ?_, rfl⟩
    obtain ⟨f, hf, hA⟩ := hF g
    exact ⟨f, hf, hA.filter_mono hle⟩
