import OMAStatements.S_mo_234294
import Mathlib

/-!
Write u i = n - μ (rev i). Since μ is antitone, i ↦ μ (rev i) is monotone, so the intervals
(l i, u i] move down and the chain condition u (i+1) ≤ l i is exactly disjointness of consecutive
intervals; the sum condition follows from the hypothesis on the total size. The shifted intervals
C i = [n - u i + i + 1, n - l i + i + 1] have strictly increasing endpoints, so they are pairwise
disjoint iff consecutive ones are, which again is the chain condition.
-/

theorem OMA.solution : type_of% @OMA.S_mo_234294.main := by
  intro m n k l μ hl hμ hln hμn hk hsum
  dsimp only
  have hmr : ∀ i j : Fin m, i ≤ j → μ i.rev ≤ μ j.rev := fun i j h => hμ (Fin.rev_le_rev.mpr h)
  have hlr : ∀ i j : Fin m, i ≤ j → l j ≤ l i := fun i j h => hl h
  have hμle : ∀ i : Fin m, μ i ≤ n := hμn
  have hsrev : ∑ i : Fin m, μ i.rev = ∑ i, μ i := by
    have := Equiv.sum_comp Fin.revPerm μ
    simpa only [Fin.revPerm_apply] using this
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => by have := h1 i; omega, ?_, ?_⟩
    · intro i j hij c hc1 hc2 hc3 hc4
      have hij' : i.val + 1 < m := by have := j.isLt; have : i.val < j.val := hij; omega
      have h := h2 i ⟨i.val + 1, hij'⟩ rfl
      have h' := hmr ⟨i.val + 1, hij'⟩ j (by rw [Fin.le_def]; have : i.val < j.val := hij; simp; omega)
      have := hμle j.rev
      omega
    · have hterm : ∀ i : Fin m, (n - μ i.rev - l i) + l i + μ i.rev = n := by
        intro i; have := h1 i; omega
      have htot : ∑ i : Fin m, (n - μ i.rev - l i) + ∑ i, l i + ∑ i : Fin m, μ i.rev = m * n := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_congr rfl
          (fun i _ => hterm i)]
        simp
      omega
  · rintro ⟨h1, h2, -⟩
    refine ⟨fun i => by have := h1 i; have := hμle i.rev; omega, ?_⟩
    intro i j hj
    by_contra hcon
    have hij : i < j := by rw [Fin.lt_def]; omega
    have hm := hmr i j hij.le
    have hll := hlr i j hij.le
    have := hμle j.rev
    have := hμle i.rev
    have := h1 j
    by_cases hne : l j < n - μ j.rev
    · exact h2 i j hij (n - μ j.rev) (by omega) (by omega) hne le_rfl
    · omega
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ⟨μ i.rev + i.val + 1, ?_⟩, ?_⟩
    · have := h1 i; rw [Finset.mem_Icc]; omega
    · intro i j hij
      rw [Finset.disjoint_left]
      intro x hx hx'
      rw [Finset.mem_Icc] at hx hx'
      have hij' : i.val + 1 < m := by have := j.isLt; have : i.val < j.val := hij; omega
      have h := h2 i ⟨i.val + 1, hij'⟩ rfl
      have h' := hmr ⟨i.val + 1, hij'⟩ j (by rw [Fin.le_def]; have : i.val < j.val := hij; simp; omega)
      have : i.val < j.val := hij
      have := hln i
      omega
  · rintro ⟨h1, h2⟩
    have hc1 : ∀ i, μ i.rev + l i ≤ n := by
      intro i
      obtain ⟨x, hx⟩ := h1 i
      rw [Finset.mem_Icc] at hx
      have := hln i
      omega
    refine ⟨hc1, ?_⟩
    intro i j hj
    by_contra hcon
    have hij : i < j := by rw [Fin.lt_def]; omega
    have hll := hlr i j hij.le
    have := hln i
    have := hln j
    have := hc1 i
    have hx1 : n + i.val + 1 - l i ∈ Finset.Icc (μ i.rev + i.val + 1) (n + i.val + 1 - l i) := by
      rw [Finset.mem_Icc]; omega
    have hx2 : n + i.val + 1 - l i ∈ Finset.Icc (μ j.rev + j.val + 1) (n + j.val + 1 - l j) := by
      rw [Finset.mem_Icc]; omega
    exact Finset.disjoint_left.mp (h2 i j hij) hx1 hx2
