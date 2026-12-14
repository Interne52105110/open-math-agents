import OMAStatements.S_mo_477903
import Mathlib

/-!
Use Fourier coordinates, in which the shift multiplies the two nonconstant
coordinates by inverse cube roots of unity. The product determines the
second coordinate once a nonzero first coordinate has been matched.
-/

open OMA.S_mo_477903 in
theorem OMA.solution : type_of% @OMA.S_mo_477903.main := by
  intro a ha
  let b := -1 - a
  have aa : a ^ 2 = b := by unfold b; linear_combination ha
  have ab : a * b = 1 := by unfold b; linear_combination -ha
  have bb : b ^ 2 = a := by unfold b; linear_combination ha
  have a3 : a ^ 3 = 1 := by rw [pow_succ, aa, mul_comm, ab]
  have b3 : b ^ 3 = 1 := by rw [pow_succ, bb, ab]
  let U := fun p : ℂ × ℂ × ℂ => p.1 + a * p.2.1 + b * p.2.2
  let V := fun p : ℂ × ℂ × ℂ => p.1 + b * p.2.1 + a * p.2.2
  let W := fun p : ℂ × ℂ × ℂ => p.1 + p.2.1 + p.2.2
  let F := fun u v w : ℂ =>
    ((w + u + v) / 3, (w + b * u + a * v) / 3, (w + a * u + b * v) / 3)
  have form (p) : quotientMap a p = (U p ^ 3, V p ^ 3, U p * V p, W p) := by
    unfold quotientMap
    rw [aa]
  have su (p) : U (cycShift p) = b * U p := by
    dsimp [U, cycShift]
    linear_combination -p.2.1 * ab - p.2.2 * bb
  have sv (p) : V (cycShift p) = a * V p := by
    dsimp [V, cycShift]
    linear_combination -p.2.1 * ab - p.2.2 * aa
  have rot (p) : quotientMap a (cycShift p) = quotientMap a p := by
    rw [form, form p, su, sv, mul_pow, mul_pow, b3, a3, one_mul, one_mul,
      mul_mul_mul_comm b _ a, mul_comm b a, ab, one_mul]
    dsimp [W, cycShift]
    rw [add_comm _ p.1, add_assoc]
  have left (p) : F (U p) (V p) (W p) = p := by
    rcases p with ⟨x,y,z⟩
    apply Prod.ext
    · dsimp [F, U, V, W, b]
      ring
    apply Prod.ext
    · dsimp [F, U, V, W, b]
      linear_combination ((z - y) * 2 / 3) * ha
    · dsimp [F, U, V, W, b]
      linear_combination ((y - z) * 2 / 3) * ha
  refine ⟨rot, ?_, ?_⟩
  · intro x y z w
    constructor
    · rintro ⟨p,h⟩
      rw [form, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      exact (mul_pow _ _ _).symm
    intro h
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 3)
    obtain ⟨v, hv, huv⟩ : ∃ v : ℂ, v ^ 3 = y ∧ u * v = z := by
      by_cases e : u = 0
      · obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq y (by decide : 0 < 3)
        rw [← hu, e, zero_pow (by decide : 3 ≠ 0), zero_mul] at h
        exact ⟨v, hv, by rw [e, zero_mul, eq_zero_of_pow_eq_zero h.symm]⟩
      · refine ⟨z / u, ?_, mul_div_cancel₀ _ e⟩
        rw [div_pow, ← h, ← hu, mul_div_cancel_left₀ _ (pow_ne_zero 3 e)]
    have eu : U (F u v w) = u := by
      dsimp [U, F, b]
      linear_combination ((v - u) * 2 / 3) * ha
    have ev : V (F u v w) = v := by
      dsimp [V, F, b]
      linear_combination ((u - v) * 2 / 3) * ha
    have ew : W (F u v w) = w := by dsimp [W, F, b]; ring
    exact ⟨F u v w, by rw [form, eu, ev, ew, hu, hv, huv]⟩
  · have roots (x y : ℂ) (h : x ^ 3 = y ^ 3) :
        y = x ∨ y = a * x ∨ y = b * x := by
      have e : (y - x) * ((y - a * x) * (y - b * x)) = 0 := by
        unfold b
        linear_combination -h - (y - x) * x ^ 2 * ha
      simpa only [mul_eq_zero, sub_eq_zero] using e
    intro p q
    constructor
    · intro h
      have matchPoint (r) (e : quotientMap a r = quotientMap a q)
          (hu : U q = U r) (hv : U q = 0 → V q = V r) : q = r := by
        rw [form, form q, Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at e
        have v : V q = V r := by
          by_cases hz : U q = 0
          · exact hv hz
          · apply mul_left_cancel₀ hz
            exact e.2.2.1.symm.trans (by rw [hu])
        exact (left q).symm.trans (by rw [hu, v, e.2.2.2.symm, left])
      have h1 := (rot p).trans h
      have h2 := (rot (cycShift p)).trans h1
      have eqs := h
      rw [form, form q, Prod.mk.injEq, Prod.mk.injEq] at eqs
      by_cases hz : U q = 0
      · have hp : U p = 0 := eq_zero_of_pow_eq_zero (eqs.1.trans (by rw [hz]; norm_num))
        rcases roots _ _ eqs.2.1 with e | e | e
        · exact Or.inl (matchPoint p h (hz.trans hp.symm) fun _ => e)
        · exact Or.inr (Or.inl (matchPoint _ h1 (by rw [su,hp,mul_zero,hz])
            fun _ => by rw [sv,e]))
        · exact Or.inr (Or.inr (matchPoint _ h2 (by rw [su,su,hp,mul_zero,mul_zero,hz])
            fun _ => by rw [sv,sv,← mul_assoc,← sq,aa,e]))
      · rcases roots _ _ eqs.1 with e | e | e
        · exact Or.inl (matchPoint p h e fun he => (hz he).elim)
        · exact Or.inr (Or.inr (matchPoint _ h2 (by rw [su,su,← mul_assoc,← sq,bb,e])
            fun he => (hz he).elim))
        · exact Or.inr (Or.inl (matchPoint _ h1 (by rw [su,e]) fun he => (hz he).elim))
    · rintro (rfl | rfl | rfl)
      · rfl
      · exact (rot p).symm
      · exact ((rot (cycShift p)).trans (rot p)).symm
