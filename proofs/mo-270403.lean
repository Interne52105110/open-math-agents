import OMAStatements.S_mo_270403
import Mathlib

/-!
Embed the two-torus as the first two factors of the three-torus, lifted by the linear map
x ↦ (x 0, x 1, 0). The frame vectors are orthonormal, so the volume is one; the Kähler form
gives one on the frame. The last column of the complex 4 × 4 matrix is zero (the T² part is 0),
so the holomorphic volume term vanishes and the Cayley form also gives one.
-/

open OMA.S_mo_270403 in
theorem OMA.solution : type_of% @OMA.S_mo_270403.main := by
  let L : Coord 2 →L[ℝ] Coord 3 := ContinuousLinearMap.pi
    (![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1, 0] : Fin 3 → (Coord 2 →L[ℝ] ℝ × ℝ))
  have hL : ∀ x, L x = ![x 0, x 1, 0] := by
    intro x
    funext i
    fin_cases i <;> rfl
  let j : Torus 2 → Torus 3 := fun t => ![t 0, t 1, 0]
  have hjc : Continuous j := by
    apply continuous_pi
    intro i
    fin_cases i
    exacts [continuous_apply 0, continuous_apply 1, continuous_const]
  have hji : Function.Injective j := by
    intro s t h
    funext i
    fin_cases i
    exacts [congrFun h 0, congrFun h 1]
  have hk0 : kahler (0 : Coord 1) 0 = 0 := by simp [kahler]
  have hm0 : metric (0 : Coord 1) 0 = 0 := by simp [metric]
  have h0 : L (positiveFrame 0) = ![(1, 0), (0, 0), (0, 0)] := (hL _).trans rfl
  have h1 : L (positiveFrame 1) = ![(0, 1), (0, 0), (0, 0)] := (hL _).trans rfl
  have h2 : L (positiveFrame 2) = ![(0, 0), (1, 0), (0, 0)] := (hL _).trans rfl
  have h3 : L (positiveFrame 3) = ![(0, 0), (0, 1), (0, 0)] := (hL _).trans rfl
  have hW : wedgeHalfSquare kahler (fun i => L (positiveFrame i)) = 1 := by
    norm_num [wedgeHalfSquare, h0, h1, h2, h3, kahler, Fin.sum_univ_succ]
  have hW2 : wedgeHalfSquare (fun u w : Coord 3 × Coord 1 => kahler u.1 w.1 + kahler u.2 w.2)
      (fun i => (L (positiveFrame i), 0)) = 1 := by
    simp only [wedgeHalfSquare, hk0, add_zero]
    exact hW
  have hG : (fun j k : Fin 4 => metric (L (positiveFrame j)) (L (positiveFrame k))) =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext j k
    fin_cases j <;> fin_cases k <;>
      norm_num [hL, metric, positiveFrame, Fin.sum_univ_succ, Matrix.one_apply]
  have hV : volume metric (fun i => L (positiveFrame i)) = 1 := by
    simp only [volume]
    rw [hG, Matrix.det_one, Real.sqrt_one]
  have hV2 : volume (fun (u v : Coord 3 × Coord 1) => metric u.1 v.1 + metric u.2 v.2)
      (fun i => (L (positiveFrame i), 0)) = 1 := by
    simp only [volume, hm0, add_zero]
    rw [hG, Matrix.det_one, Real.sqrt_one]
  have hcay : ∀ v : Fin 4 → Coord 3 × Coord 1, (∀ j, (v j).2 = 0) →
      cayley v = wedgeHalfSquare (fun u w => kahler u.1 w.1 + kahler u.2 w.2) v := by
    intro v hv
    unfold cayley
    have hd : ∀ M : Matrix (Fin 4) (Fin 4) ℂ, (∀ i, M i 3 = 0) → M.det = 0 :=
      fun M h => Matrix.det_eq_zero_of_column_eq_zero 3 h
    refine add_eq_left.mpr ((congrArg Complex.re (hd _ fun j => ?_)).trans Complex.zero_re)
    show Complex.mk (Fin.append (v j).1 (v j).2 (3 : Fin 4)).1
      (Fin.append (v j).1 (v j).2 (3 : Fin 4)).2 = 0
    have hx : Fin.append (v j).1 (v j).2 (3 : Fin 4) = (v j).2 0 := Fin.append_right _ _ 0
    rw [hx, hv j]
    simp [Complex.ext_iff]
  refine ⟨j, L, hjc.isClosedEmbedding hji,
    (hjc.prodMk continuous_const).isClosedEmbedding (fun s t h => hji (congrArg Prod.fst h)),
    ?_, ?_, hW.trans hV.symm, (hcay _ (fun _ => rfl)).trans (hW2.trans hV2.symm)⟩
  · intro x y h
    rw [hL, hL] at h
    funext i
    fin_cases i
    exacts [congrFun h 0, congrFun h 1]
  · intro x
    rw [hL]
    funext i
    fin_cases i <;> rfl
