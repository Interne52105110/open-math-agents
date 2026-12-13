import OMAStatements.S_mo_407995
import Mathlib

/-!
Project onto strictly increasing index pairs. Adding the conjugate
projection recovers the off-diagonal part. On fixed tensors this is
exactly the symmetrization of the projected tensor.
-/

open OMA.S_mo_407995 in
theorem OMA.solution : type_of% @OMA.S_mo_407995.main := by
  intro ι V _ _ _ b
  let B := b.tensorProduct b
  let C := TensorProduct.comm (ZMod 2) V V
  let P := B.constr (ZMod 2) (fun k : ι × ι => if k.1 < k.2 then B k else 0)
  have pe (i j : ι) : P (B (i,j)) = if i < j then B (i,j) else 0 :=
    B.constr_basis (ZMod 2) _ _
  have ce (i j : ι) : C (B (i,j)) = B (j,i) := by
    simp [B, C]
  have diag (x) (h : x ∈ diagSubmodule b) : C x = x ∧ P x = 0 := by
    unfold diagSubmodule at h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      dsimp only
      rw [← Module.Basis.tensorProduct_apply]
      change C (B (i,i)) = B (i,i) ∧ P (B (i,i)) = 0
      exact ⟨ce i i, by rw [pe, if_neg (lt_irrefl _)]⟩
    | zero => simp
    | add x y _ _ hx hy => simp [hx.1, hx.2, hy.1, hy.2]
    | smul a x _ hx => simp [hx.1, hx.2]
  have off (x) (h : x ∈ offDiagSubmodule b) :
      P x + C (P (C x)) = x ∧ P x + C (P x) ∈ symOffDiagSubmodule b := by
    unfold offDiagSubmodule at h
    induction h using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,j,hij,rfl⟩ := hx
      rw [← Module.Basis.tensorProduct_apply]
      change P (B (i,j)) + C (P (C (B (i,j)))) = B (i,j) ∧
        P (B (i,j)) + C (P (B (i,j))) ∈ symOffDiagSubmodule b
      rw [ce, pe, pe]
      rcases lt_or_gt_of_ne hij with h | h
      · rw [if_pos h, if_neg (not_lt.mpr h.le), map_zero, add_zero, ce]
        exact ⟨rfl, Submodule.subset_span ⟨i,j,h,by simp [B]⟩⟩
      · rw [if_neg (not_lt.mpr h.le), if_pos h, ce]
        simp
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [map_add]
      exact ⟨by rw [add_add_add_comm, hx.1, hy.1],
        by rw [add_add_add_comm]; exact Submodule.add_mem _ hx.2 hy.2⟩
    | smul a x _ hx =>
      simp only [map_smul, ← smul_add, hx.1]
      exact ⟨trivial, Submodule.smul_mem _ _ hx.2⟩
  refine ⟨⟨?_, ?_⟩, fun x h => (diag x h).1, ?_⟩
  · rw [disjoint_iff]
    apply eq_bot_iff.mpr
    intro x hx
    obtain ⟨h1,h2⟩ := diag x hx.1
    have e := (off x hx.2).1
    rw [h1,h2,map_zero,add_zero] at e
    rw [Submodule.mem_bot]
    exact e.symm
  · rw [codisjoint_iff]
    apply eq_top_iff.mpr
    rw [← B.span_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,j⟩,rfl⟩
    by_cases h : i = j
    · subst j
      exact Submodule.mem_sup_left (Submodule.subset_span ⟨i, by simp [B]⟩)
    · exact Submodule.mem_sup_right (Submodule.subset_span ⟨i,j,h,by simp [B]⟩)
  · ext x
    constructor
    · rintro ⟨hx,h⟩
      have he := (off x hx).1
      change C x = x at h
      rw [h] at he
      exact he ▸ (off x hx).2
    · intro hx
      change x ∈ symOffDiagSubmodule b at hx
      change x ∈ offDiagSubmodule b ∧ C x = x
      unfold symOffDiagSubmodule at hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨i,j,h,rfl⟩ := hx
        refine ⟨Submodule.add_mem _ (Submodule.subset_span ⟨i,j,h.ne,rfl⟩)
          (Submodule.subset_span ⟨j,i,h.ne',rfl⟩), ?_⟩
        simp [C, add_comm]
      | zero => simp
      | add x y _ _ hx hy => exact ⟨Submodule.add_mem _ hx.1 hy.1, by rw [map_add,hx.2,hy.2]⟩
      | smul a x _ hx => exact ⟨Submodule.smul_mem _ a hx.1, by rw [map_smul,hx.2]⟩
