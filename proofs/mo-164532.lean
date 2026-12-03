import OMAStatements.S_mo_164532
import Mathlib

/-!
The row map of x is `LinearMap.lsum x`, and `lsum` is a linear equivalence. A family x is a left
solution exactly when its row map vanishes on the range of the block map (test on the vectors
`Pi.single j v`, whose image is the column j of M). So left solutions correspond, through `lsum`, to
linear maps vanishing on the range, i.e. to linear maps out of the cokernel (`liftQ` and `mkQ`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_164532.main := by
  intro K V _ _ _ m n M
  have hrow : ∀ {p : ℕ} (x : Fin p → Module.End K V) (w : Fin p → V),
      OMA.S_mo_164532.operatorRow x w = ∑ i, x i (w i) := by
    intro x w
    simp [OMA.S_mo_164532.operatorRow]
  have hb : ∀ (j : Fin n) (v : V),
      OMA.S_mo_164532.operatorBlock M (Pi.single j v) = fun i => M i j v :=
    fun j v => funext fun i => LinearMap.lsum_piSingle (R := K) (φ := fun _ => V) (S := K) (f := M i) (i := j) (x := v)
  have hkey : ∀ x : Fin m → Module.End K V, (∀ j v, ∑ i, x i (M i j v) = 0) ↔
      LinearMap.range (OMA.S_mo_164532.operatorBlock M) ≤
        LinearMap.ker (OMA.S_mo_164532.operatorRow x) := by
    intro x
    constructor
    · rintro h _ ⟨w, rfl⟩
      rw [LinearMap.mem_ker, hrow]
      simp only [OMA.S_mo_164532.operatorBlock, LinearMap.pi_apply, hrow, map_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ => h j (w j)
    · intro h j v
      have h1 := h (LinearMap.mem_range_self _ (Pi.single j v))
      rw [LinearMap.mem_ker, hb, hrow] at h1
      exact h1
  refine ⟨{ toFun := fun x => (LinearMap.range (OMA.S_mo_164532.operatorBlock M)).liftQ
              (OMA.S_mo_164532.operatorRow x.1) ((hkey x.1).1 x.2),
            invFun := fun φ => ⟨(LinearMap.lsum K (fun _ => V) K).symm
              (φ.comp (LinearMap.range (OMA.S_mo_164532.operatorBlock M)).mkQ), (hkey _).2 (by
                show _ ≤ LinearMap.ker (LinearMap.lsum K (fun _ => V) K _)
                rw [LinearEquiv.apply_symm_apply]
                intro w hw
                rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
                  (Submodule.Quotient.mk_eq_zero _).2 hw, map_zero])⟩,
            left_inv := by
              intro x
              apply Subtype.ext
              show (LinearMap.lsum K (fun _ => V) K).symm _ = x.1
              rw [Submodule.liftQ_mkQ]
              exact LinearEquiv.symm_apply_apply _ _,
            right_inv := by
              intro φ
              apply Submodule.linearMap_qext
              show (Submodule.liftQ _ _ _).comp _ = _
              rw [Submodule.liftQ_mkQ]
              exact LinearEquiv.apply_symm_apply _ _ },
    fun x => Submodule.liftQ_mkQ _ _ _⟩
