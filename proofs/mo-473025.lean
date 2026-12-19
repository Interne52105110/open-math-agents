import OMAStatements.S_mo_473025
import Mathlib

/-!
All four parts reduce to polynomial identities in the entries, checked by `linear_combination`
(the explicit inverse satisfies `u * det P = 1`).
(1) The first column of `P` is a unimodular `χ`-eigenvector; conversely a unimodular eigenvector
`(x, y)` is completed to `P = [[x, 0], [y, 1]]` or `[[x, -1], [y, 0]]`.
(2) The second coordinate `y'` of `P⁻¹ w` satisfies `(χ(g₀) - 1) y' = 0`, so `w = t • P e₁`.
(3) `P = [[χ₀ - d, -b], [c, a - 1]]` has unit determinant (unit plus non-unit in a local ring).
(4) `ρ(n) = diag(1 + nε, 1 - nε)`; an ordinary form would force `ε • P e₁ = 0`, hence `ε = 0`.
-/

open OMA.S_mo_473025 in
theorem OMA.solution : type_of% @OMA.S_mo_473025.main := by
  have hdu : ∀ {A : Type} [CommRing A] (P : GL2 A),
      P.detUnit.inv * (P.mat.a * P.mat.d - P.mat.b * P.mat.c) = 1 := by
    intro A _ P
    have h := P.detUnit.inv_val
    rw [← P.det_eq] at h
    exact h
  have alg1 : ∀ {R : Type} [CommRing R] (p q r s u a b c d χ : R),
      u * (p * s - q * r) = 1 →
      (u*s*a + -(u*q)*c)*p + (u*s*b + -(u*q)*d)*r = χ →
      (-(u*r)*a + u*p*c)*p + (-(u*r)*b + u*p*d)*r = 0 →
      (-(u*r)*a + u*p*c)*q + (-(u*r)*b + u*p*d)*s = 1 →
      a*p + b*r = χ*p ∧ c*p + d*r = χ*r ∧ a*d - b*c = χ := by
    intro R _ p q r s u a b c d χ hu ha hc hd
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (-(a*p+b*r)) * hu + p * ha + q * hc
    · linear_combination (-(c*p+d*r)) * hu + r * ha + s * hc
    · linear_combination (-(a*d-b*c)*(u*(p*s-q*r)+1)) * hu
        + ((-(u*r)*a + u*p*c)*q + (-(u*r)*b + u*p*d)*s) * ha + χ * hd
        - ((u*s*a + -(u*q)*c)*q + (u*s*b + -(u*q)*d)*s) * hc
  have alg2 : ∀ {R : Type} [CommRing R] (p q r s u a b c d χ χi : R),
      u * (p * s - q * r) = 1 → χi * χ = 1 →
      a*p + b*r = χ*p → c*p + d*r = χ*r → a*d - b*c = χ →
      (u*s*a + -(u*q)*c)*p + (u*s*b + -(u*q)*d)*r = χ ∧
      (-(u*r)*a + u*p*c)*p + (-(u*r)*b + u*p*d)*r = 0 ∧
      (-(u*r)*a + u*p*c)*q + (-(u*r)*b + u*p*d)*s = 1 := by
    intro R _ p q r s u a b c d χ χi hu hχ h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (u*s) * h1 - (u*q) * h2 + χ * hu
    · linear_combination (-(u*r)) * h1 + (u*p) * h2
    · linear_combination
        (χi*(-(((-(u*r)*a + u*p*c)*q + (-(u*r)*b + u*p*d)*s)*(u*s))
          - ((u*s*a + -(u*q)*c)*q + (u*s*b + -(u*q)*d)*s)*(u*r))) * h1
        + (χi*(((-(u*r)*a + u*p*c)*q + (-(u*r)*b + u*p*d)*s)*(u*q)
          + ((u*s*a + -(u*q)*c)*q + (u*s*b + -(u*q)*d)*s)*(u*p))) * h2
        + (χi*(χ*(u*(p*s-q*r)+1)
          - ((-(u*r)*a + u*p*c)*q + (-(u*r)*b + u*p*d)*s)*χ)) * hu
        + (χi*(u*(p*s-q*r))^2) * h3
        - (((-(u*r)*a + u*p*c)*q + (-(u*r)*b + u*p*d)*s) - 1) * hχ
  have alg3 : ∀ {R : Type} [CommRing R] (p q r s u a b c d χ v w1 w2 : R),
      u * (p * s - q * r) = 1 → v * (χ - 1) = 1 →
      (-(u*r)*a + u*p*c)*p + (-(u*r)*b + u*p*d)*r = 0 →
      (-(u*r)*a + u*p*c)*q + (-(u*r)*b + u*p*d)*s = 1 →
      a*w1 + b*w2 = χ*w1 → c*w1 + d*w2 = χ*w2 →
      w1 = u*(s*w1 - q*w2) * p ∧ w2 = u*(s*w1 - q*w2) * r := by
    intro R _ p q r s u a b c d χ v w1 w2 hu hv hc hd h1 h2
    have hy0 : (χ - 1) * (u*(-r*w1 + p*w2)) = 0 := by
      linear_combination (u*(-r*w1 + p*w2)) * hd + (u*(s*w1 - q*w2)) * hc
        + (u*(p*s-q*r)*u*r) * h1 - (u*(p*s-q*r)*u*p) * h2 - (χ*(u*(-r*w1 + p*w2))) * hu
    have hy : u*(-r*w1 + p*w2) = 0 := by
      linear_combination v * hy0 - (u*(-r*w1 + p*w2)) * hv
    exact ⟨by linear_combination q * hy - w1 * hu, by linear_combination s * hy - w2 * hu⟩
  have alg4 : ∀ {R : Type} [CommRing R] (a b c d χ u : R),
      a*d - b*c = χ → a + d = χ + 1 → u * ((χ - d) * (a - 1) - (-b) * c) = 1 →
      (u*(a-1)*a + -(u*(-b))*c)*(χ-d) + (u*(a-1)*b + -(u*(-b))*d)*c = χ ∧
      (u*(a-1)*a + -(u*(-b))*c)*(-b) + (u*(a-1)*b + -(u*(-b))*d)*(a-1) = 0 ∧
      (-(u*c)*a + u*(χ-d)*c)*(χ-d) + (-(u*c)*b + u*(χ-d)*d)*c = 0 ∧
      (-(u*c)*a + u*(χ-d)*c)*(-b) + (-(u*c)*b + u*(χ-d)*d)*(a-1) = 1 := by
    intro R _ a b c d χ u hdet htr hu
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination χ * hu + (u*(a-1)*χ) * htr - (u*(a-1)) * hdet
    · linear_combination (u*b) * hdet - (u*b) * htr
    · linear_combination (-(u*c*χ)) * htr + (u*c) * hdet
    · linear_combination hu + (u*(χ-d)) * hdet - (u*(χ-d)) * htr
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro I _ A _ hloc ρ χ
    constructor
    · rintro ⟨P, hP⟩
      refine ⟨(P.mat.a, P.mat.c), ?_, fun g => ?_⟩
      · have hδ : IsUnit (P.mat.a * P.mat.d + -(P.mat.b * P.mat.c)) := by
          rw [← sub_eq_add_neg]
          exact ⟨P.detUnit, P.det_eq.symm⟩
        rcases hloc.2 _ _ hδ with h | h
        · exact Or.inl (isUnit_of_mul_isUnit_left h)
        · have h' := h.neg
          rw [neg_neg] at h'
          exact Or.inr (isUnit_of_mul_isUnit_right h')
      · obtain ⟨ha, hc, hd⟩ := hP g
        obtain ⟨e1, e2, e3⟩ := alg1 P.mat.a P.mat.b P.mat.c P.mat.d P.detUnit.inv
          (ρ.toFun g).mat.a (ρ.toFun g).mat.b (ρ.toFun g).mat.c (ρ.toFun g).mat.d (χ g).1
          (hdu P) ha hc hd
        exact ⟨Prod.ext e1 e2, e3⟩
    · rintro ⟨⟨x, y⟩, hv, hg⟩
      have fin : ∀ P : GL2 A, P.mat.a = x → P.mat.c = y → IsOrdinary ρ χ := by
        intro P hx hy
        refine ⟨P, fun g => ?_⟩
        have h1 : (ρ.toFun g).mat.a * P.mat.a + (ρ.toFun g).mat.b * P.mat.c =
            (χ g).1 * P.mat.a := by
          rw [hx, hy]
          exact congrArg Prod.fst (hg g).1
        have h2 : (ρ.toFun g).mat.c * P.mat.a + (ρ.toFun g).mat.d * P.mat.c =
            (χ g).1 * P.mat.c := by
          rw [hx, hy]
          exact congrArg Prod.snd (hg g).1
        exact alg2 P.mat.a P.mat.b P.mat.c P.mat.d P.detUnit.inv _ _ _ _ (χ g).1 (χ g).inv
          (hdu P) (χ g).inv_val h1 h2 (hg g).2
      rcases hv with hx | hy
      · obtain ⟨U, hU⟩ := hx
        exact fin ⟨⟨x, 0, y, 1⟩, U, by rw [hU]; show x * 1 - 0 * y = x; ring⟩ rfl rfl
      · obtain ⟨U, hU⟩ := hy
        exact fin ⟨⟨x, -1, y, 0⟩, U, by rw [hU]; show x * 0 - -1 * y = y; ring⟩ rfl rfl
  · rintro I _ A _ ρ χ P hP ⟨g0, hg0⟩ ⟨w1, w2⟩ hw
    obtain ⟨V, hV⟩ := hg0
    have hv : V.inv * ((χ g0).1 - 1) = 1 := by
      rw [← hV]
      exact V.inv_val
    obtain ⟨_, hc, hd⟩ := hP g0
    obtain ⟨e1, e2⟩ := alg3 P.mat.a P.mat.b P.mat.c P.mat.d P.detUnit.inv
      (ρ.toFun g0).mat.a (ρ.toFun g0).mat.b (ρ.toFun g0).mat.c (ρ.toFun g0).mat.d (χ g0).1
      V.inv w1 w2 (hdu P) hv hc hd (congrArg Prod.fst (hw g0)) (congrArg Prod.snd (hw g0))
    exact ⟨P.detUnit.inv * (P.mat.d * w1 - P.mat.b * w2), Prod.ext e1 e2⟩
  · intro A _ hloc M χ₀ hdet htr ha hd hc
    have hU1 : IsUnit ((χ₀.1 - M.mat.d) * (M.mat.a - 1)) := hd.mul ha
    have hN : ¬ IsUnit ((-M.mat.b) * M.mat.c) := fun h => hc (isUnit_of_mul_isUnit_right h)
    have hδ : IsUnit ((χ₀.1 - M.mat.d) * (M.mat.a - 1) - (-M.mat.b) * M.mat.c) := by
      by_contra hcon
      have h' : IsUnit (((χ₀.1 - M.mat.d) * (M.mat.a - 1) - (-M.mat.b) * M.mat.c) +
          (-M.mat.b) * M.mat.c) := by
        rw [sub_add_cancel]
        exact hU1
      rcases hloc.2 _ _ h' with h | h
      · exact hcon h
      · exact hN h
    obtain ⟨U, hU⟩ := hδ
    have hu : U.inv * ((χ₀.1 - M.mat.d) * (M.mat.a - 1) - (-M.mat.b) * M.mat.c) = 1 := by
      rw [← hU]
      exact U.inv_val
    obtain ⟨e1, e2, e3, e4⟩ := alg4 M.mat.a M.mat.b M.mat.c M.mat.d χ₀.1 U.inv hdet htr hu
    refine ⟨⟨⟨χ₀.1 - M.mat.d, -M.mat.b, M.mat.c, M.mat.a - 1⟩, U, hU.symm⟩, ?_⟩
    have ext : ∀ X : Mat2 A, X.a = χ₀.1 → X.b = 0 → X.c = 0 → X.d = 1 →
        X = ⟨χ₀.1, 0, 0, 1⟩ := by
      intro X h1 h2 h3 h4
      show Mat2.mk X.a X.b X.c X.d = _
      rw [h1, h2, h3, h4]
    exact ext _ e1 e2 e3 e4
  · intro k _ hk
    have hm : ∀ x y : k, (DualNum.mk 1 x : DualNum k) * DualNum.mk 1 y = DualNum.mk 1 (x + y) := by
      intro x y
      show DualNum.mk (1 * 1) (1 * y + x * 1) = DualNum.mk 1 (x + y)
      congr 1 <;> ring
    have hdet1 : ∀ n : ℤ, Mat2.det (⟨DualNum.mk 1 (n : k), 0, 0, DualNum.mk 1 (-(n : k))⟩ :
        Mat2 (DualNum k)) = 1 := by
      intro n
      show DualNum.mk 1 (n : k) * DualNum.mk 1 (-(n : k)) - 0 * 0 = DualNum.mk 1 0
      rw [hm, mul_zero, sub_zero, add_neg_cancel]
    refine ⟨⟨fun g => ⟨⟨DualNum.mk 1 (g.val : k), 0, 0, DualNum.mk 1 (-(g.val : k))⟩, 1,
      by rw [Units.val_one]; exact hdet1 g.val⟩, ?_, fun g h => ?_⟩, fun _ => rfl,
      fun g => hdet1 g.val, ?_⟩
    · show Mat2.mk (DualNum.mk 1 ((0 : ℤ) : k)) 0 0 (DualNum.mk 1 (-((0 : ℤ) : k))) =
        Mat2.mk (DualNum.mk 1 0) 0 0 (DualNum.mk 1 0)
      rw [Int.cast_zero, neg_zero]
    · show Mat2.mk (DualNum.mk 1 ((g.val + h.val : ℤ) : k)) 0 0
          (DualNum.mk 1 (-((g.val + h.val : ℤ) : k))) =
        Mat2.mk (DualNum.mk 1 (g.val : k) * DualNum.mk 1 (h.val : k) + 0 * 0)
          (DualNum.mk 1 (g.val : k) * 0 + 0 * DualNum.mk 1 (-(h.val : k)))
          (0 * DualNum.mk 1 (h.val : k) + DualNum.mk 1 (-(g.val : k)) * 0)
          (0 * 0 + DualNum.mk 1 (-(g.val : k)) * DualNum.mk 1 (-(h.val : k)))
      rw [hm, hm]
      simp only [mul_zero, zero_mul, add_zero, zero_add, Int.cast_add, neg_add]
    · rintro ⟨P, hP⟩
      obtain ⟨ha, hc, hd⟩ := hP ⟨1⟩
      obtain ⟨e1, e2, -⟩ := alg1 P.mat.a P.mat.b P.mat.c P.mat.d P.detUnit.inv
        (DualNum.mk 1 ((1 : ℤ) : k)) 0 0 (DualNum.mk 1 (-((1 : ℤ) : k)))
        ((1 : (DualNum k)ˣ) : DualNum k) (hdu P) ha hc hd
      have he : DualNum.mk 1 ((1 : ℤ) : k) = 1 + DualNum.mk 0 1 := by
        show DualNum.mk 1 ((1 : ℤ) : k) = DualNum.mk (1 + 0) (0 + 1)
        rw [Int.cast_one, add_zero, zero_add]
      have hf : DualNum.mk 1 (-((1 : ℤ) : k)) = 1 - DualNum.mk 0 1 := by
        show DualNum.mk 1 (-((1 : ℤ) : k)) = DualNum.mk (1 + -0) (0 + -1)
        rw [Int.cast_one, neg_zero, add_zero, zero_add]
      rw [he, Units.val_one] at e1
      rw [hf, Units.val_one] at e2
      have hεp : DualNum.mk 0 1 * P.mat.a = 0 := by linear_combination e1
      have hεr : DualNum.mk 0 1 * P.mat.c = 0 := by linear_combination -e2
      have hε : (DualNum.mk 0 1 : DualNum k) = 0 := by
        linear_combination (P.detUnit.inv * P.mat.d) * hεp - (P.detUnit.inv * P.mat.b) * hεr
          - (DualNum.mk 0 1 : DualNum k) * hdu P
      exact hk (congrArg DualNum.eps hε)
