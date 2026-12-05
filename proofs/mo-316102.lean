import OMAStatements.S_mo_316102
import Mathlib

/-!
Split P into the roots whose preimage under w lies in P and the others. The map a ↦ w a is a
bijection between the roots of P sent into P and the first part, and a ↦ -(w a) is a bijection
between the roots of P sent outside P and the second part. Hence w (∑ P) = ∑ G - ∑ N, which is
∑ P - 2 ∑ N. The second part is checked on the singleton {1} in ℤ.
-/

theorem OMA.solution : type_of% @OMA.S_mo_316102.main := by
  refine ⟨?_, ⟨1, by simp, by simp, by simp, by simp⟩⟩
  intro V _ _ P w hP hw
  have hS := Finset.sum_filter_add_sum_filter_not P (fun a => w.symm a ∈ P) (fun a => a)
  have hT := Finset.sum_filter_add_sum_filter_not P (fun a => w a ∈ P) (fun a => w a)
  have hA : ∑ a ∈ P.filter (fun a => w a ∈ P), w a
      = ∑ b ∈ P.filter (fun a => w.symm a ∈ P), b := by
    apply Finset.sum_nbij' (fun a => w a) (fun b => w.symm b)
    · intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      rw [w.symm_apply_apply]
      exact ⟨ha.2, ha.1⟩
    · intro b hb
      simp only [Finset.mem_filter] at hb ⊢
      rw [w.apply_symm_apply]
      exact ⟨hb.2, hb.1⟩
    · intro a _
      exact w.symm_apply_apply a
    · intro b _
      exact w.apply_symm_apply b
    · intro a _
      rfl
  have hB : ∑ a ∈ P.filter (fun a => ¬ w a ∈ P), w a
      = -∑ b ∈ P.filter (fun a => ¬ w.symm a ∈ P), b := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_nbij' (fun a => -(w a)) (fun b => -(w.symm b))
    · intro a ha
      simp only [Finset.mem_filter] at ha ⊢
      have h1 := (hw a).mpr (Or.inl ha.1)
      refine ⟨h1.resolve_left ha.2, ?_⟩
      rw [map_neg, w.symm_apply_apply]
      exact hP a ha.1
    · intro b hb
      simp only [Finset.mem_filter] at hb ⊢
      have h1 := (hw (w.symm b)).mp (Or.inl (by rw [w.apply_symm_apply]; exact hb.1))
      refine ⟨h1.resolve_left hb.2, ?_⟩
      rw [map_neg, w.apply_symm_apply]
      exact hP b hb.1
    · intro a _
      simp only [map_neg, AddEquiv.symm_apply_apply, neg_neg]
    · intro b _
      simp only [map_neg, AddEquiv.apply_symm_apply, neg_neg]
    · intro a _
      exact (neg_neg _).symm
  have hM : w (∑ a ∈ P, a) = ∑ a ∈ P, w a := map_sum w (fun a => a) P
  rw [hM, ← hT, hA, hB, ← hS]
  abel
