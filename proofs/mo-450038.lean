import OMAStatements.S_mo_450038
import Mathlib

/-!
Part 1 is rewriting with the group-action axioms (witnesses `g2⁻¹ g g1` and `g2 h g1⁻¹`).
Part 2 follows from applying the linear functional to the antisymmetry and Jacobi axioms.
Part 3 is explicit coordinate computation in `so(3)` (cross product) and `sl_2`; the
obstruction uses `ξ([u, [u, e3]]) = -(u0² + u1²)`.
-/

open OMA.S_mo_450038 in
theorem OMA.solution : type_of% @OMA.S_mo_450038.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G M V mul one inv actM actV mu xi _ _ hinv hinv' hM1 hMmul hV1 hVmul hequiv
    refine ⟨?_, ?_⟩
    · intro m eta g hg hm
      refine ⟨?_, ?_, hg⟩
      · rw [hequiv, hm, ← hg, ← hVmul, hinv, hV1]
      · rw [← hMmul, hinv', hM1]
    · intro m1 m2 eta1 eta2 g1 g2 h1 _ h2 _
      constructor
      · rintro ⟨g, hgm, hge⟩
        refine ⟨mul (inv g2) (mul g g1), ?_, ?_⟩
        · rw [hVmul, hVmul, h1, hge, ← h2, ← hVmul, hinv, hV1]
        · rw [hMmul, hMmul, ← hMmul g1, hinv', hM1, hgm]
      · rintro ⟨h, hxi, hm⟩
        refine ⟨mul g2 (mul h (inv g1)), ?_, ?_⟩
        · rw [hMmul, hMmul, hm, ← hMmul, hinv', hM1]
        · rw [hVmul, hVmul, ← h1, ← hVmul (inv g1), hinv, hV1, hxi, h2]
  · intro g add smul bracket xi hadd hsmul hbl hbr hsl hsr hskew halt hjac
    have hz : ∀ x, xi (smul 0 x) = 0 := fun x => by rw [hsmul, zero_mul]
    have k0 : ∀ x, kksForm bracket xi x x = 0 := fun x => by
      show xi (bracket x x) = 0
      rw [halt, hz]
    have ksk : ∀ x y, kksForm bracket xi x y = -kksForm bracket xi y x := fun x y => by
      have h := hadd (bracket x y) (bracket y x)
      rw [hskew, hz] at h
      show xi (bracket x y) = -xi (bracket y x)
      linarith
    have kjac : ∀ x y z, kksForm bracket xi (bracket x y) z +
        kksForm bracket xi (bracket y z) x + kksForm bracket xi (bracket z x) y = 0 :=
      fun x y z => by
        have h := congrArg xi (hjac x y z)
        rw [hadd, hadd, hz] at h
        exact h
    refine ⟨k0, ksk, kjac, ?_, ?_, ?_⟩
    · intro x y hx hy
      refine ⟨?_, ?_, ?_⟩
      · intro w
        have h1 : xi (bracket x w) = 0 := hx w
        have h2 : xi (bracket y w) = 0 := hy w
        show xi (bracket (add x y) w) = 0
        rw [hbl, hadd, h1, h2, add_zero]
      · intro c w
        have h1 : xi (bracket x w) = 0 := hx w
        show xi (bracket (smul c x) w) = 0
        rw [hsl, hsmul, h1, mul_zero]
      · intro w
        have h1 := kjac x y w
        have h2 : kksForm bracket xi (bracket y w) x = 0 := by rw [ksk, hx, neg_zero]
        have h3 : kksForm bracket xi (bracket w x) y = 0 := by rw [ksk, hy, neg_zero]
        linarith
    · intro x y z hx
      have h1 := kjac x y z
      have h2 : kksForm bracket xi (bracket y z) x = 0 := by rw [ksk, hx, neg_zero]
      have h3 : kksForm bracket xi y (bracket x z) + kksForm bracket xi y (bracket z x) = 0 := by
        show xi (bracket y (bracket x z)) + xi (bracket y (bracket z x)) = 0
        rw [← hadd, ← hbr, hskew, hsr, hz]
      have h4 := ksk (bracket z x) y
      linarith
    · intro B hB b1 b2 r1 r2 hb1 hb2 hr1 hr2
      have h1 : xi (bracket b1 b2) = 0 := hB b1 b2 hb1 hb2
      have h2 : xi (bracket b1 r2) = 0 := by
        have h5 := ksk b1 r2
        have h6 : kksForm bracket xi r2 b1 = 0 := hr2 b1
        rw [h6, neg_zero] at h5
        exact h5
      have h3 : xi (bracket r1 b2) = 0 := hr1 b2
      have h4 : xi (bracket r1 r2) = 0 := hr1 r2
      show xi (bracket (add b1 r1) (add b2 r2)) = 0
      rw [hbl, hadd, hbr, hbr, hadd, hadd]
      linarith
  · have c0 : ∀ u v : Fin 3 → ℚ, so3Bracket u v 0 = u 1 * v 2 - u 2 * v 1 := fun _ _ => rfl
    have c1 : ∀ u v : Fin 3 → ℚ, so3Bracket u v 1 = u 2 * v 0 - u 0 * v 2 := fun _ _ => rfl
    have c2 : ∀ u v : Fin 3 → ℚ, so3Bracket u v 2 = u 0 * v 1 - u 1 * v 0 := fun _ _ => rfl
    have m00 : ∀ X : ℚ × ℚ × ℚ, sl2Mat X 0 0 = X.1 := fun _ => rfl
    have m01 : ∀ X : ℚ × ℚ × ℚ, sl2Mat X 0 1 = X.2.1 := fun _ => rfl
    have m10 : ∀ X : ℚ × ℚ × ℚ, sl2Mat X 1 0 = X.2.2 := fun _ => rfl
    have m11 : ∀ X : ℚ × ℚ × ℚ, sl2Mat X 1 1 = -X.1 := fun _ => rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u
      funext i
      fin_cases i
      · show so3Bracket u u 0 = 0
        rw [c0]
        ring
      · show so3Bracket u u 1 = 0
        rw [c1]
        ring
      · show so3Bracket u u 2 = 0
        rw [c2]
        ring
    · intro u v w i
      fin_cases i
      · show so3Bracket (so3Bracket u v) w 0 + so3Bracket (so3Bracket v w) u 0 +
          so3Bracket (so3Bracket w u) v 0 = 0
        simp only [c0, c1, c2]
        ring
      · show so3Bracket (so3Bracket u v) w 1 + so3Bracket (so3Bracket v w) u 1 +
          so3Bracket (so3Bracket w u) v 1 = 0
        simp only [c0, c1, c2]
        ring
      · show so3Bracket (so3Bracket u v) w 2 + so3Bracket (so3Bracket v w) u 2 +
          so3Bracket (so3Bracket w u) v 2 = 0
        simp only [c0, c1, c2]
        ring
    · intro u
      constructor
      · intro h
        have h1 := h (fun i => if i = 1 then 1 else 0)
        have h2 := h (fun i => if i = 0 then 1 else 0)
        simp [kksForm, so3Xi, c2] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h0, h1⟩ v
        show so3Bracket u v 2 = 0
        rw [c2, h0, h1]
        ring
    · intro B hE hcl hiso u hu
      have hw : B (so3Bracket u so3E3) := hcl u so3E3 hu hE
      have h := hiso u (so3Bracket u so3E3) hu hw
      have a0 : so3E3 0 = 0 := rfl
      have a1 : so3E3 1 = 0 := rfl
      have a2 : so3E3 2 = 1 := rfl
      have e : so3Xi (so3Bracket u (so3Bracket u so3E3)) = -(u 0 * u 0 + u 1 * u 1) := by
        show so3Bracket u (so3Bracket u so3E3) 2 = -(u 0 * u 0 + u 1 * u 1)
        rw [c2, c1, c0, a0, a1, a2]
        ring
      rw [e] at h
      have s0 := mul_self_nonneg (u 0)
      have s1 := mul_self_nonneg (u 1)
      have z0 : u 0 * u 0 = 0 := by linarith
      have z1 : u 1 * u 1 = 0 := by linarith
      exact ⟨mul_self_eq_zero.mp z0, mul_self_eq_zero.mp z1⟩
    · intro X Y i j
      fin_cases i <;> fin_cases j
      · show mat2Mul (sl2Mat X) (sl2Mat Y) 0 0 - mat2Mul (sl2Mat Y) (sl2Mat X) 0 0 =
          sl2Mat (sl2Bracket X Y) 0 0
        simp only [mat2Mul, m00, m01, m10, sl2Bracket]
        ring
      · show mat2Mul (sl2Mat X) (sl2Mat Y) 0 1 - mat2Mul (sl2Mat Y) (sl2Mat X) 0 1 =
          sl2Mat (sl2Bracket X Y) 0 1
        simp only [mat2Mul, m00, m01, m11, sl2Bracket]
        ring
      · show mat2Mul (sl2Mat X) (sl2Mat Y) 1 0 - mat2Mul (sl2Mat Y) (sl2Mat X) 1 0 =
          sl2Mat (sl2Bracket X Y) 1 0
        simp only [mat2Mul, m00, m10, m11, sl2Bracket]
        ring
      · show mat2Mul (sl2Mat X) (sl2Mat Y) 1 1 - mat2Mul (sl2Mat Y) (sl2Mat X) 1 1 =
          sl2Mat (sl2Bracket X Y) 1 1
        simp only [mat2Mul, m01, m10, m11, sl2Bracket]
        ring
    · intro X
      simp only [sl2Bracket]
      ring_nf
    · intro X Y Z
      simp only [sl2Bracket]
      ring_nf
    · intro X
      constructor
      · intro h
        have h1 := h (0, 0, 1)
        have h2 := h (0, 1, 0)
        simp [kksForm, sl2Xi, sl2Bracket] at h1 h2
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hb, hc⟩ Y
        show 2 * (X.2.1 * Y.2.2 - X.2.2 * Y.2.1) = 0
        rw [hb, hc]
        ring
    · intro X Y hX hY
      have hX' : X.2.2 = 0 := hX
      have hY' : Y.2.2 = 0 := hY
      refine ⟨?_, ?_⟩
      · show 2 * (X.2.2 * Y.1 - X.1 * Y.2.2) = 0
        rw [hX', hY']
        ring
      · show 2 * (X.2.1 * Y.2.2 - X.2.2 * Y.2.1) = 0
        rw [hX', hY']
        ring
    · intro X h
      have h2 := h (0, 1, 0)
      simp [kksForm, sl2Xi, sl2Bracket] at h2
      show X.2.2 = 0
      linarith
    · refine ⟨(0, 1, 0), rfl, ?_⟩
      intro h
      have h1 := h (0, 0, 1)
      simp [kksForm, sl2Xi, sl2Bracket] at h1
