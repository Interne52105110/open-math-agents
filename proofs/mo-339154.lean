import OMAStatements.S_mo_339154
import Mathlib

/-!
Subtract the mean trace times the identity. Trace detects the scalar
summand and is invariant under orthogonal conjugation.
-/

open OMA.S_mo_339154 in
theorem OMA.solution : type_of% @OMA.S_mo_339154.main := by
  intro n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  let I : Matrix (Fin n) (Fin n) ℝ := 1
  have sc (A : Matrix (Fin n) (Fin n) ℝ) :
      A ∈ scalarMat n ↔ ∃ c : ℝ, c • I = A := Submodule.mem_span_singleton
  have si (c : ℝ) : (c • I).transpose = c • I := by simp [I]
  have tr (c : ℝ) : (c • I).trace = c * n := by simp [I]
  refine ⟨le_antisymm ?_ ?_, ?_, ?_, ?_, ?_⟩
  · apply sup_le
    · intro A h
      obtain ⟨c,rfl⟩ := (sc A).mp h
      exact si c
    · exact fun _ h => h.1
  · intro A h
    change A.transpose = A at h
    let c := A.trace / n
    refine Submodule.mem_sup.mpr ⟨c • I, (sc _).mpr ⟨c,rfl⟩, A - c • I,
      ⟨?_, ?_⟩, by abel⟩
    · rw [Matrix.transpose_sub, h, si]
    · rw [Matrix.trace_sub, tr]
      unfold c
      rw [div_mul_cancel₀ _ hn', sub_self]
  · apply eq_bot_iff.mpr
    intro A h
    obtain ⟨c,rfl⟩ := (sc A).mp h.1
    have hz : (c • I).trace = 0 := h.2.2
    rw [tr] at hz
    rw [(mul_eq_zero.mp hz).resolve_right hn', zero_smul]
    exact Submodule.zero_mem _
  · intro he
    have h := (sc I).mpr ⟨1, one_smul _ _⟩
    rw [he, Submodule.mem_bot] at h
    exact hn' (by simpa [I] using congrArg Matrix.trace h)
  · intro he
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i,j]
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.single i i 1 - Matrix.single j j 1
    have ha : A ∈ tracelessSym n := by
      constructor <;> simp [A]
    rw [he, Submodule.mem_bot] at ha
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) ha
    simp [A, hij.symm] at h
  · intro Q
    have hq := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Q.property
    have hq' := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q.property
    have hs (A : Matrix (Fin n) (Fin n) ℝ) (ha : A.transpose = A) :
        (Q.val * A * Q.val.transpose).transpose = Q.val * A * Q.val.transpose := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
        ha, Matrix.mul_assoc]
    refine ⟨?_, fun A h => ⟨hs A h.1, ?_⟩, hs⟩
    · intro A h
      obtain ⟨c,rfl⟩ := (sc A).mp h
      apply (sc _).mpr
      exact ⟨c, by simp [I, hq]⟩
    · rw [Matrix.trace_mul_cycle, hq', one_mul]
      exact h.2
