import OMAStatements.S_mo_257607
import Mathlib

/-!
Expand the doubling formulas over the base field. Over the rationals
an isotropic combination with vanishing first coordinate has zero
octonion component. Polarizing again eliminates its second coordinate.
In the split case use two equal quaternion components.
-/

open OMA.S_mo_257607 in
theorem OMA.solution : type_of% @OMA.S_mo_257607.main := by
  have laws (F : Type) [Field F] (a b c : F) (x y : Oct F) :
      octNorm a b c (octMul a b c x y) = octNorm a b c x * octNorm a b c y ∧
      octMul a b c (octMul a b c y x) (octConj x) = octSmul (octNorm a b c x) y := by
    constructor
    · simp only [octNorm, quatNorm, quadNorm, octMul, quatMul, quatConj,
        quatAdd, quatSmul, quadAdd, quadMul, quadSmul, quadConj, quadNeg]
      ring
    · obtain ⟨⟨⟨x₀,x₁⟩,⟨x₂,x₃⟩⟩,⟨⟨x₄,x₅⟩,⟨x₆,x₇⟩⟩⟩ := x
      obtain ⟨⟨⟨y₀,y₁⟩,⟨y₂,y₃⟩⟩,⟨⟨y₄,y₅⟩,⟨y₆,y₇⟩⟩⟩ := y
      simp only [octNorm, quatNorm, quadNorm, octMul, quatMul, quatConj, quatNeg,
        quatAdd, quatSmul, quadAdd, quadMul, quadSmul, quadConj, quadNeg,
        octConj, octSmul, Oct.mk.injEq, Quat.mk.injEq, Quad.mk.injEq]
      repeat' apply And.intro
      all_goals ring
  refine ⟨?_, laws, ?_, ?_, ?_⟩
  · intro F _ a b c x y
    simp [cayleyQuad, octNorm, quatNorm, quadNorm, octZero]
  · intro F _ a b c u hu hn
    refine ⟨fun x => by rw [(laws F a b c u x).1, hn, zero_mul], ?_⟩
    intro z hz
    have e := (laws F a b c z u).2.symm
    rw [hz] at e
    have k (w : Oct F) : octMul a b c octZero w = octZero := by
      simp [octMul, octZero, quatMul, quatAdd, quatSmul, quadMul, quadAdd, quadSmul, quadConj]
    rw [k] at e
    by_contra h
    apply hu
    obtain ⟨⟨⟨u₀,u₁⟩,⟨u₂,u₃⟩⟩,⟨⟨u₄,u₅⟩,⟨u₆,u₇⟩⟩⟩ := u
    simpa [octSmul, quatSmul, quadSmul, octZero, h] using e
  · intro v w hv hw hp
    let Q := cayleyQuad (-1 : ℚ) (-1) (-1)
    have comb (s t : ℚ) : Q (vecAdd (vecSmul s v) (vecSmul t w)) = 0 := by
      calc
        _ = s^2 * Q v + t^2 * Q w + s*t*cayleyPolar (-1) (-1) (-1) v w := by
          simp only [Q, cayleyPolar, cayleyQuad, vecAdd, vecSmul, octSmul, quatSmul,
            quadSmul, octAdd, quatAdd, quadAdd, octNorm, quatNorm, quadNorm]
          ring
        _ = 0 := by unfold Q; rw [hv, hw, hp]; ring
    have zero (u : ℚ × ℚ × Oct ℚ) (h : Q u = 0) (k : u.1 = 0 ∨ u.2.1 = 0) :
        u.2.2 = octZero := by
      have e := mul_eq_zero.mpr k
      unfold Q cayleyQuad at h
      rw [e] at h
      obtain ⟨r,s,⟨⟨⟨a,b⟩,⟨c,d⟩⟩,⟨⟨i,j⟩,⟨m,n⟩⟩⟩⟩ := u
      simp only [octNorm, quatNorm, quadNorm] at h
      have h' : (a^2+b^2)+(c^2+d^2)+((i^2+j^2)+(m^2+n^2)) = 0 := by linarith
      have pair (x y : ℚ) (e : x^2+y^2 = 0) : x = 0 ∧ y = 0 := by
        simpa using (add_eq_zero_iff_of_nonneg (sq_nonneg x) (sq_nonneg y)).mp e
      have four (x y z w : ℚ) (e : x^2+y^2+(z^2+w^2) = 0) :
          (x = 0 ∧ y = 0) ∧ (z = 0 ∧ w = 0) := by
        obtain ⟨p,q⟩ := (add_eq_zero_iff_of_nonneg (by positivity : 0 ≤ x^2+y^2)
          (by positivity : 0 ≤ z^2+w^2)).mp e
        exact ⟨pair x y p, pair z w q⟩
      obtain ⟨p,q⟩ := (add_eq_zero_iff_of_nonneg (by positivity : 0 ≤ a^2+b^2+(c^2+d^2))
        (by positivity : 0 ≤ i^2+j^2+(m^2+n^2))).mp h'
      simp only [octZero, Oct.mk.injEq, Quat.mk.injEq, Quad.mk.injEq]
      exact ⟨four a b c d p, four i j m n q⟩
    by_cases hz : v.1 = 0 ∧ w.1 = 0
    · by_cases hy : w.2.1 = 0 ∧ v.2.1 = 0
      · refine ⟨1,0,Or.inl one_ne_zero, ?_⟩
        exact Prod.ext (by simp [vecAdd, vecSmul, hz.1])
          (Prod.ext (by simp [vecAdd, vecSmul, hy.2])
            (zero _ (comb 1 0) (Or.inl (by simp [vecAdd, vecSmul, hz.1]))))
      · refine ⟨w.2.1,-v.2.1, by simp only [neg_ne_zero]; tauto, ?_⟩
        exact Prod.ext (by simp [vecAdd, vecSmul, hz.1, hz.2])
          (Prod.ext (by simp only [vecAdd, vecSmul]; ring)
            (zero _ (comb w.2.1 (-v.2.1)) (Or.inl (by simp [vecAdd, vecSmul, hz.1, hz.2]))))
    · refine ⟨w.1,-v.1, by simp only [neg_ne_zero]; tauto, ?_⟩
      have h := zero _ (comb w.1 (-v.1)) (Or.inl (by simp only [vecAdd, vecSmul]; ring))
      let u := vecAdd (vecSmul w.1 v) (vecSmul (-v.1) w)
      have hu : u.1 = 0 := by simp only [u, vecAdd, vecSmul]; ring
      have hh : u.2.2 = octZero := h
      have plus (s t : ℚ) : Q (vecAdd u (vecAdd (vecSmul s v) (vecSmul t w))) = 0 := by
        have eq : vecAdd u (vecAdd (vecSmul s v) (vecSmul t w)) =
            vecAdd (vecSmul (w.1+s) v) (vecSmul (-v.1+t) w) := by
          simp only [u, vecAdd, vecSmul, octAdd, octSmul, quatAdd, quatSmul, quadAdd,
            quadSmul, Prod.mk.injEq, Oct.mk.injEq, Quat.mk.injEq, Quad.mk.injEq]
          repeat' apply And.intro
          all_goals ring
        rw [eq, comb]
      have prod (s t : ℚ) : (s*v.1+t*w.1) * u.2.1 = 0 := by
        have e := plus s t
        have g := comb s t
        simp [Q, cayleyQuad, vecAdd, hu, hh, octZero, octAdd, quatAdd, quadAdd,
          octNorm, quatNorm, quadNorm, vecSmul] at e g
        linear_combination e - g
      have k : u.2.1 = 0 := by
        by_contra hn
        apply hz
        exact ⟨by simpa using (mul_eq_zero.mp (prod 1 0)).resolve_right hn,
          by simpa using (mul_eq_zero.mp (prod 0 1)).resolve_right hn⟩
      exact Prod.ext hu (Prod.ext k hh)
  · intro F _ a b
    let d (r s t u z : F) : F × F × Oct F :=
      (r,0,⟨⟨⟨s,t⟩,⟨u,z⟩⟩,⟨⟨s,t⟩,⟨u,z⟩⟩⟩)
    let e := ![d 1 0 0 0 0, d 0 1 0 0 0, d 0 0 1 0 0, d 0 0 0 1 0, d 0 0 0 0 1]
    have prop (i : Fin 5) : (e i).2.1 = 0 ∧ (e i).2.2.fst = (e i).2.2.snd := by
      fin_cases i <;> exact ⟨rfl,rfl⟩
    have iso (i : Fin 5) : cayleyQuad a b 1 (e i) = 0 := by
      simp [cayleyQuad, octNorm, (prop i).1, (prop i).2]
    refine ⟨e, iso, ?_, ?_⟩
    · intro i j
      rw [cayleyPolar, iso, iso]
      simp [cayleyQuad, vecAdd, octNorm, octAdd, (prop i).1, (prop j).1,
        (prop i).2, (prop j).2]
    · intro s h i
      simp [e, d, vecAdd, vecSmul, octAdd, octSmul, quatAdd, quatSmul, quadAdd,
        quadSmul, octZero] at h
      fin_cases i <;> simp_all
