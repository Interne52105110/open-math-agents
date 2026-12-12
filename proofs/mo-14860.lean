import OMAStatements.S_mo_14860
import Mathlib

/-!
For each `A : AssocAlg` we package its operations into a Mathlib `Ring` instance, restate the
goals in ring notation (definitional unfolding) and finish with `noncomm_ring`/`abel`.
Matrix identities are checked entry by entry.  For the surjectivity statement, given a
derivation `E` of `M_2(A)`, the Leibniz rule on the matrix units determines `E e11, E e21, E e12`
in terms of three scalars; with `W = [[0, q], [p, s]]` the derivation `E' = E - [W, .]` kills the
matrix units, so `E' (diag x x)` commutes with them, hence is `diag (D x) (D x)`, `D` is a
derivation of `A`, and `E' = phi1 D` by decomposing a matrix along the matrix units.
The witnesses on the dual numbers are direct computations.
-/

open OMA.S_mo_14860 in
theorem OMA.solution : type_of% @OMA.S_mo_14860.main := by
  have hpart2 : part2_morita_invariance := by
    intro A
    let _ : Ring A.car := @Ring.ofMinimalAxioms A.car ⟨A.add⟩ ⟨A.mul⟩ ⟨A.neg⟩ ⟨A.zero⟩ ⟨A.one⟩
      A.add_assoc A.zero_add (fun a => (A.add_comm _ _).trans (A.add_neg_cancel a)) A.mul_assoc
      A.one_mul A.mul_one A.left_distrib A.right_distrib
    have mext : ∀ X Y : Mat2 A.car, X.m11 = Y.m11 → X.m12 = Y.m12 → X.m21 = Y.m21 →
        X.m22 = Y.m22 → X = Y := by
      intro X Y h1 h2 h3 h4
      cases X
      cases Y
      rw [Mat2.mk.injEq]
      exact ⟨h1, h2, h3, h4⟩
    have mulE : ∀ X Y : Mat2 A.car, (mat2Of A).mul X Y =
        ⟨X.m11 * Y.m11 + X.m12 * Y.m21, X.m11 * Y.m12 + X.m12 * Y.m22,
          X.m21 * Y.m11 + X.m22 * Y.m21, X.m21 * Y.m12 + X.m22 * Y.m22⟩ := fun _ _ => rfl
    have addE : ∀ X Y : Mat2 A.car, (mat2Of A).add X Y =
        ⟨X.m11 + Y.m11, X.m12 + Y.m12, X.m21 + Y.m21, X.m22 + Y.m22⟩ := fun _ _ => rfl
    have subE : ∀ X Y : Mat2 A.car, (mat2Of A).sub X Y =
        ⟨X.m11 - Y.m11, X.m12 - Y.m12, X.m21 - Y.m21, X.m22 - Y.m22⟩ := fun _ _ => rfl
    have phi0E : ∀ a : A.car, phi0 A a = ⟨a, 0, 0, a⟩ := fun _ => rfl
    have phi1E : ∀ (f : A.car → A.car) (X : Mat2 A.car), phi1 A f X =
        ⟨f X.m11, f X.m12, f X.m21, f X.m22⟩ := fun _ _ => rfl
    have h1 : ∀ a, IsCenter A a → IsCenter (mat2Of A) (phi0 A a) := by
      intro a ha (X : Mat2 A.car)
      have hc : ∀ x : A.car, a * x = x * a := ha
      apply mext <;> simp only [mulE, phi0E] <;> rw [hc] <;> noncomm_ring
    have h2 : ∀ X, IsCenter (mat2Of A) X → IsCenter A (psi0 A X) := by
      intro X hX x
      have h := congrArg Mat2.m11 (hX (Mat2.mk x 0 0 0))
      change X.m11 * x + X.m12 * 0 = x * X.m11 + 0 * X.m21 at h
      change X.m11 * x = x * X.m11
      rw [mul_zero, add_zero, zero_mul, add_zero] at h
      exact h
    have h3 : ∀ a, psi0 A (phi0 A a) = a := fun _ => rfl
    have h4 : ∀ X, IsCenter (mat2Of A) X → phi0 A (psi0 A X) = X := by
      intro X hX
      have k1 := congrArg Mat2.m11 (hX (Mat2.mk 0 1 0 0))
      change X.m11 * 0 + X.m12 * 0 = 0 * X.m11 + 1 * X.m21 at k1
      have k2 := congrArg Mat2.m12 (hX (Mat2.mk 0 1 0 0))
      change X.m11 * 1 + X.m12 * 0 = 0 * X.m12 + 1 * X.m22 at k2
      have k3 := congrArg Mat2.m11 (hX (Mat2.mk 0 0 1 0))
      change X.m11 * 0 + X.m12 * 1 = 0 * X.m11 + 0 * X.m21 at k3
      have hr : X.m21 = 0 := by
        have e : X.m21 = (0 * X.m11 + 1 * X.m21) - (X.m11 * 0 + X.m12 * 0) := by noncomm_ring
        rw [← k1, sub_self] at e
        exact e
      have hq : X.m12 = 0 := by
        have e : X.m12 = (X.m11 * 0 + X.m12 * 1) - (0 * X.m11 + 0 * X.m21) := by noncomm_ring
        rw [k3, sub_self] at e
        exact e
      have hs : X.m22 = X.m11 := by
        have e : X.m22 = X.m11 + ((0 * X.m12 + 1 * X.m22) - (X.m11 * 1 + X.m12 * 0)) := by
          noncomm_ring
        rw [← k2, sub_self, add_zero] at e
        exact e
      exact mext _ _ rfl hq.symm hr.symm hs.symm
    have h5 : ∀ a b, phi0 A (A.mul a b) = (mat2Of A).mul (phi0 A a) (phi0 A b) := by
      intro a b
      change phi0 A (a * b) = _
      apply mext <;> simp only [mulE, phi0E] <;> noncomm_ring
    have h6 : ∀ f, IsDer A f → IsDer (mat2Of A) (phi1 A f) := by
      intro f hf
      obtain ⟨hfa0, hfm0⟩ := hf
      have hfa : ∀ x y : A.car, f (x + y) = f x + f y := hfa0
      have hfm : ∀ x y : A.car, f (x * y) = x * f y + f x * y := hfm0
      refine And.intro (fun (X Y : Mat2 A.car) => ?_) (fun (X Y : Mat2 A.car) => ?_)
      · apply mext <;> simp only [addE, phi1E] <;> exact hfa _ _
      · apply mext <;> simp only [mulE, addE, phi1E] <;> rw [hfa, hfm, hfm] <;> abel
    have h7 : ∀ a X, phi1 A (delta0 A a) X = delta0 (mat2Of A) (phi0 A a) X := by
      intro a (X : Mat2 A.car)
      change phi1 A (fun x => a * x - x * a) X =
        (mat2Of A).sub ((mat2Of A).mul (phi0 A a) X) ((mat2Of A).mul X (phi0 A a))
      apply mext <;> simp only [subE, mulE, phi0E, phi1E] <;> noncomm_ring
    have h8 : ∀ f g X, phi1 A (gBracket11 A f g) X =
        gBracket11 (mat2Of A) (phi1 A f) (phi1 A g) X := fun _ _ _ => rfl
    have h9 : ∀ f a, IsDer A f → phi0 A (gBracket10 f a) = gBracket10 (phi1 A f) (phi0 A a) := by
      intro f a hf
      obtain ⟨hfa0, _⟩ := hf
      have hfa : ∀ x y : A.car, f (x + y) = f x + f y := hfa0
      have hf0 : f 0 = 0 := by
        have h := hfa 0 0
        rw [add_zero] at h
        have e : f 0 = (f 0 + f 0) - f 0 := by abel
        rw [← h, sub_self] at e
        exact e
      change (⟨f a, 0, 0, f a⟩ : Mat2 A.car) = ⟨f a, f 0, f 0, f a⟩
      rw [hf0]
    have h10 : ∀ a f X, phi1 A (gCup01 A a f) X =
        gCup01 (mat2Of A) (phi0 A a) (phi1 A f) X := by
      intro a f (X : Mat2 A.car)
      change phi1 A (fun x => a * f x) X = (mat2Of A).mul (phi0 A a) (phi1 A f X)
      apply mext <;> simp only [mulE, phi0E, phi1E] <;> noncomm_ring
    have h11 : ∀ f, IsDer A f → (IsInnerDer (mat2Of A) (phi1 A f) ↔ IsInnerDer A f) := by
      intro f _
      constructor
      · rintro ⟨W, hW⟩
        refine Exists.intro W.m11 (fun x => ?_)
        have h := congrArg Mat2.m11 (hW (Mat2.mk x 0 0 0))
        change f x = (W.m11 * x + W.m12 * 0) - (x * W.m11 + 0 * W.m21) at h
        change f x = W.m11 * x - x * W.m11
        rw [h]
        noncomm_ring
      · rintro ⟨a, ha⟩
        refine Exists.intro (phi0 A a) (fun X => ?_)
        have hfe : f = delta0 A a := funext ha
        rw [hfe]
        exact h7 a X
    have h12 : ∀ E, IsDer (mat2Of A) E →
        ∃ D : A.car → A.car, ∃ W : (mat2Of A).car,
          IsDer A D ∧ ∀ X, E X = addC1 (mat2Of A) (phi1 A D) (delta0 (mat2Of A) W) X := by
      let _ : Ring (Mat2 A.car) := @Ring.ofMinimalAxioms (Mat2 A.car) ⟨(mat2Of A).add⟩
        ⟨(mat2Of A).mul⟩ ⟨(mat2Of A).neg⟩ ⟨(mat2Of A).zero⟩ ⟨(mat2Of A).one⟩
        (mat2Of A).add_assoc (mat2Of A).zero_add
        (fun a => ((mat2Of A).add_comm _ _).trans ((mat2Of A).add_neg_cancel a))
        (mat2Of A).mul_assoc (mat2Of A).one_mul (mat2Of A).mul_one (mat2Of A).left_distrib
        (mat2Of A).right_distrib
      have mulE' : ∀ X Y : Mat2 A.car, X * Y =
          ⟨X.m11 * Y.m11 + X.m12 * Y.m21, X.m11 * Y.m12 + X.m12 * Y.m22,
            X.m21 * Y.m11 + X.m22 * Y.m21, X.m21 * Y.m12 + X.m22 * Y.m22⟩ := fun _ _ => rfl
      have addE' : ∀ X Y : Mat2 A.car, X + Y =
          ⟨X.m11 + Y.m11, X.m12 + Y.m12, X.m21 + Y.m21, X.m22 + Y.m22⟩ := fun _ _ => rfl
      have subE' : ∀ X Y : Mat2 A.car, X - Y =
          ⟨X.m11 - Y.m11, X.m12 - Y.m12, X.m21 - Y.m21, X.m22 - Y.m22⟩ := fun _ _ => rfl
      have zeroE' : (0 : Mat2 A.car) = ⟨0, 0, 0, 0⟩ := rfl
      intro (E : Mat2 A.car → Mat2 A.car) hE
      obtain ⟨hEa0, hEm0⟩ := hE
      have hEa : ∀ X Y : Mat2 A.car, E (X + Y) = E X + E Y := hEa0
      have hEm : ∀ X Y : Mat2 A.car, E (X * Y) = X * E Y + E X * Y := hEm0
      obtain ⟨e11, he11⟩ : ∃ e : Mat2 A.car, e = Mat2.mk 1 0 0 0 := ⟨_, rfl⟩
      obtain ⟨e12, he12⟩ : ∃ e : Mat2 A.car, e = Mat2.mk 0 1 0 0 := ⟨_, rfl⟩
      obtain ⟨e21, he21⟩ : ∃ e : Mat2 A.car, e = Mat2.mk 0 0 1 0 := ⟨_, rfl⟩
      have le11 : ∀ Z : Mat2 A.car, e11 * Z = ⟨Z.m11, Z.m12, 0, 0⟩ := by
        intro Z
        rw [he11]
        apply mext <;> simp only [mulE'] <;> noncomm_ring
      have re11 : ∀ Z : Mat2 A.car, Z * e11 = ⟨Z.m11, 0, Z.m21, 0⟩ := by
        intro Z
        rw [he11]
        apply mext <;> simp only [mulE'] <;> noncomm_ring
      have le21 : ∀ Z : Mat2 A.car, e21 * Z = ⟨0, 0, Z.m11, Z.m12⟩ := by
        intro Z
        rw [he21]
        apply mext <;> simp only [mulE'] <;> noncomm_ring
      have re21 : ∀ Z : Mat2 A.car, Z * e21 = ⟨Z.m12, 0, Z.m22, 0⟩ := by
        intro Z
        rw [he21]
        apply mext <;> simp only [mulE'] <;> noncomm_ring
      have le12 : ∀ Z : Mat2 A.car, e12 * Z = ⟨Z.m21, Z.m22, 0, 0⟩ := by
        intro Z
        rw [he12]
        apply mext <;> simp only [mulE'] <;> noncomm_ring
      have re12 : ∀ Z : Mat2 A.car, Z * e12 = ⟨0, Z.m11, 0, Z.m21⟩ := by
        intro Z
        rw [he12]
        apply mext <;> simp only [mulE'] <;> noncomm_ring
      have u1 : e11 * e11 = e11 := by
        rw [he11]
        apply mext <;> simp only [mulE'] <;> noncomm_ring
      have u2 : e11 * e21 = 0 := by
        rw [he11, he21, zeroE']
        apply mext <;> simp only [mulE'] <;> noncomm_ring
      have u3 : e21 * e11 = e21 := by
        rw [he11, he21]
        apply mext <;> simp only [mulE'] <;> noncomm_ring
      have u4 : e11 * e12 = e12 := by
        rw [he11, he12]
        apply mext <;> simp only [mulE'] <;> noncomm_ring
      have u5 : e12 * e11 = 0 := by
        rw [he11, he12, zeroE']
        apply mext <;> simp only [mulE'] <;> noncomm_ring
      have u6 : e12 * e21 = e11 := by
        rw [he11, he12, he21]
        apply mext <;> simp only [mulE'] <;> noncomm_ring
      have hE0 : E 0 = 0 := by
        have h := hEa 0 0
        rw [add_zero] at h
        have e : E 0 = (E 0 + E 0) - E 0 := by abel
        rw [← h, sub_self] at e
        exact e
      have L1 := hEm e11 e11
      rw [u1, le11, re11] at L1
      have a11 := congrArg Mat2.m11 L1
      change (E e11).m11 = (E e11).m11 + (E e11).m11 at a11
      have a22 := congrArg Mat2.m22 L1
      change (E e11).m22 = 0 + 0 at a22
      have L2 := hEm e11 e21
      rw [u2, hE0, le11, re21] at L2
      have b11 := congrArg Mat2.m11 L2
      change (0 : A.car) = (E e21).m11 + (E e11).m12 at b11
      have b12 := congrArg Mat2.m12 L2
      change (0 : A.car) = (E e21).m12 + 0 at b12
      have L3 := hEm e21 e11
      rw [u3, le21, re11] at L3
      have c22 := congrArg Mat2.m22 L3
      change (E e21).m22 = (E e11).m12 + 0 at c22
      have L4 := hEm e11 e12
      rw [u4, le11, re12] at L4
      have d21 := congrArg Mat2.m21 L4
      change (E e12).m21 = 0 + 0 at d21
      have d22 := congrArg Mat2.m22 L4
      change (E e12).m22 = 0 + (E e11).m21 at d22
      have L5 := hEm e12 e11
      rw [u5, hE0, le12, re11] at L5
      have f11 := congrArg Mat2.m11 L5
      change (0 : A.car) = (E e11).m21 + (E e12).m11 at f11
      have L6 := hEm e12 e21
      rw [u6, le12, re21] at L6
      have g11 := congrArg Mat2.m11 L6
      change (E e11).m11 = (E e21).m21 + (E e12).m12 at g11
      have hp11 : (E e11).m11 = 0 := by
        have e : (E e11).m11 = ((E e11).m11 + (E e11).m11) - (E e11).m11 := by abel
        rw [← a11, sub_self] at e
        exact e
      have hp22 : (E e11).m22 = 0 := by
        rw [add_zero] at a22
        exact a22
      have hp12 : (E e11).m12 = -(E e21).m11 := eq_neg_of_add_eq_zero_right b11.symm
      have hq12 : (E e21).m12 = 0 := by
        rw [add_zero] at b12
        exact b12.symm
      have hq22 : (E e21).m22 = -(E e21).m11 := by
        rw [add_zero, hp12] at c22
        exact c22
      have hr21 : (E e12).m21 = 0 := by
        rw [add_zero] at d21
        exact d21
      have hr22 : (E e12).m22 = (E e11).m21 := by
        rw [zero_add] at d22
        exact d22
      have hr11 : (E e12).m11 = -(E e11).m21 := eq_neg_of_add_eq_zero_right f11.symm
      have hr12 : (E e12).m12 = -(E e21).m21 := by
        rw [hp11] at g11
        exact eq_neg_of_add_eq_zero_right g11.symm
      obtain ⟨p, q, s, hP, hQ, hR⟩ : ∃ p q s : A.car, E e11 = ⟨0, -q, p, 0⟩ ∧
          E e21 = ⟨q, 0, s, -q⟩ ∧ E e12 = ⟨-p, -s, 0, p⟩ :=
        ⟨(E e11).m21, (E e21).m11, (E e21).m21, mext _ _ hp11 hp12 rfl hp22,
          mext _ _ rfl hq12 rfl hq22, mext _ _ hr11 hr12 hr21 hr22⟩
      obtain ⟨W, hW⟩ : ∃ W : Mat2 A.car, W = ⟨0, q, p, s⟩ := ⟨_, rfl⟩
      obtain ⟨E', hE'⟩ : ∃ E' : Mat2 A.car → Mat2 A.car,
          ∀ X, E' X = E X - (W * X - X * W) :=
        ⟨fun X => E X - (W * X - X * W), fun _ => rfl⟩
      have hE'a : ∀ X Y : Mat2 A.car, E' (X + Y) = E' X + E' Y := by
        intro X Y
        rw [hE', hE', hE', hEa]
        noncomm_ring
      have hE'm : ∀ X Y : Mat2 A.car, E' (X * Y) = X * E' Y + E' X * Y := by
        intro X Y
        rw [hE', hE', hE', hEm]
        noncomm_ring
      have v11 : E' e11 = 0 := by
        rw [hE', hP, hW, he11, zeroE']
        apply mext <;> simp only [mulE', subE'] <;> noncomm_ring
      have v21 : E' e21 = 0 := by
        rw [hE', hQ, hW, he21, zeroE']
        apply mext <;> simp only [mulE', subE'] <;> noncomm_ring
      have v12 : E' e12 = 0 := by
        rw [hE', hR, hW, he12, zeroE']
        apply mext <;> simp only [mulE', subE'] <;> noncomm_ring
      obtain ⟨φ, hφ⟩ : ∃ φ : A.car → Mat2 A.car, ∀ x, φ x = ⟨x, 0, 0, x⟩ :=
        ⟨fun x => ⟨x, 0, 0, x⟩, fun _ => rfl⟩
      have c12 : ∀ x : A.car, e12 * φ x = φ x * e12 := by
        intro x
        rw [he12, hφ]
        apply mext <;> simp only [mulE'] <;> noncomm_ring
      have c21 : ∀ x : A.car, e21 * φ x = φ x * e21 := by
        intro x
        rw [he21, hφ]
        apply mext <;> simp only [mulE'] <;> noncomm_ring
      have φadd : ∀ x y : A.car, φ (x + y) = φ x + φ y := by
        intro x y
        rw [hφ, hφ, hφ]
        apply mext <;> simp only [addE'] <;> abel
      have φmul : ∀ x y : A.car, φ (x * y) = φ x * φ y := by
        intro x y
        rw [hφ, hφ, hφ]
        apply mext <;> simp only [mulE'] <;> noncomm_ring
      have Pc12 : ∀ x : A.car, E' (φ x) * e12 = e12 * E' (φ x) := by
        intro x
        have k1 := hE'm e12 (φ x)
        have k2 := hE'm (φ x) e12
        rw [v12, zero_mul, add_zero] at k1
        rw [v12, mul_zero, zero_add] at k2
        rw [← k2, ← k1, c12]
      have Pc21 : ∀ x : A.car, E' (φ x) * e21 = e21 * E' (φ x) := by
        intro x
        have k1 := hE'm e21 (φ x)
        have k2 := hE'm (φ x) e21
        rw [v21, zero_mul, add_zero] at k1
        rw [v21, mul_zero, zero_add] at k2
        rw [← k2, ← k1, c21]
      have c4 : ∀ Z : Mat2 A.car, Z * e12 = e12 * Z → Z * e21 = e21 * Z → Z = φ Z.m11 := by
        intro Z k1 k2
        rw [re12, le12] at k1
        rw [re21, le21] at k2
        rw [hφ]
        exact mext _ _ rfl (congrArg Mat2.m11 k2) (congrArg Mat2.m11 k1).symm
          (congrArg Mat2.m12 k1).symm
      obtain ⟨D, hD⟩ : ∃ D : A.car → A.car, ∀ x, D x = (E' (φ x)).m11 :=
        ⟨fun x => (E' (φ x)).m11, fun _ => rfl⟩
      have hPD : ∀ x : A.car, E' (φ x) = φ (D x) := by
        intro x
        rw [hD]
        exact c4 _ (Pc12 x) (Pc21 x)
      have hDa : ∀ x y : A.car, D (x + y) = D x + D y := by
        intro x y
        have h := hE'a (φ x) (φ y)
        rw [← φadd, hPD, hPD, hPD, ← φadd] at h
        have h' := congrArg Mat2.m11 h
        rw [hφ, hφ] at h'
        exact h'
      have hDm : ∀ x y : A.car, D (x * y) = x * D y + D x * y := by
        intro x y
        have h := hE'm (φ x) (φ y)
        rw [← φmul, hPD, hPD, hPD] at h
        have h' := congrArg Mat2.m11 h
        rw [hφ, hφ, hφ, hφ, hφ] at h'
        change D (x * y) = (x * D y + 0 * 0) + (D x * y + 0 * 0) at h'
        rw [h']
        noncomm_ring
      have hsand : ∀ (e e' : Mat2 A.car) (x : A.car), E' e = 0 → E' e' = 0 →
          E' (e * φ x * e') = e * φ (D x) * e' := by
        intro e e' x k1 k2
        rw [hE'm, hE'm, k1, k2, hPD]
        noncomm_ring
      have hdec : ∀ a b c d : A.car, (⟨a, b, c, d⟩ : Mat2 A.car) =
          e11 * φ a * e11 + e11 * φ b * e12 + e21 * φ c * e11 + e21 * φ d * e12 := by
        intro a b c d
        rw [he11, he12, he21, hφ, hφ, hφ, hφ]
        apply mext <;> simp only [mulE', addE'] <;> noncomm_ring
      have hmain : ∀ X : Mat2 A.car, E' X = ⟨D X.m11, D X.m12, D X.m21, D X.m22⟩ := by
        intro X
        calc E' X = E' (e11 * φ X.m11 * e11 + e11 * φ X.m12 * e12 + e21 * φ X.m21 * e11 +
              e21 * φ X.m22 * e12) := congrArg E' (hdec X.m11 X.m12 X.m21 X.m22)
          _ = e11 * φ (D X.m11) * e11 + e11 * φ (D X.m12) * e12 + e21 * φ (D X.m21) * e11 +
              e21 * φ (D X.m22) * e12 := by
            rw [hE'a, hE'a, hE'a, hsand _ _ _ v11 v11, hsand _ _ _ v11 v12,
              hsand _ _ _ v21 v11, hsand _ _ _ v21 v12]
          _ = ⟨D X.m11, D X.m12, D X.m21, D X.m22⟩ := (hdec _ _ _ _).symm
      refine ⟨D, W, (And.intro hDa hDm : IsDer A D), fun (X : Mat2 A.car) => ?_⟩
      change E X = (⟨D X.m11, D X.m12, D X.m21, D X.m22⟩ : Mat2 A.car) + (W * X - X * W)
      rw [← hmain X, hE']
      abel
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  refine ⟨?_, hpart2, ?_⟩
  · intro A
    let _ : Ring A.car := @Ring.ofMinimalAxioms A.car ⟨A.add⟩ ⟨A.mul⟩ ⟨A.neg⟩ ⟨A.zero⟩ ⟨A.one⟩
      A.add_assoc A.zero_add (fun a => (A.add_comm _ _).trans (A.add_neg_cancel a)) A.mul_assoc
      A.one_mul A.mul_one A.left_distrib A.right_distrib
    have hsub : ∀ f : A.car → A.car, (∀ x y : A.car, f (x + y) = f x + f y) →
        ∀ x y : A.car, f (x - y) = f x - f y := by
      intro f h x y
      have e := h (x - y) y
      rw [sub_add_cancel] at e
      rw [e, add_sub_cancel_right]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a x y
      change x * (a * y - y * a) - (a * (x * y) - x * y * a) + (a * x - x * a) * y = 0
      noncomm_ring
    · intro a
      refine And.intro (fun x y => ?_) (fun x y => ?_)
      · change a * (x + y) - (x + y) * a = (a * x - x * a) + (a * y - y * a)
        noncomm_ring
      · change a * (x * y) - x * y * a = x * (a * y - y * a) + (a * x - x * a) * y
        noncomm_ring
    · intro f g hf hg
      obtain ⟨hfa0, hfm0⟩ := hf
      obtain ⟨hga0, hgm0⟩ := hg
      have hfa : ∀ x y : A.car, f (x + y) = f x + f y := hfa0
      have hfm : ∀ x y : A.car, f (x * y) = x * f y + f x * y := hfm0
      have hga : ∀ x y : A.car, g (x + y) = g x + g y := hga0
      have hgm : ∀ x y : A.car, g (x * y) = x * g y + g x * y := hgm0
      refine And.intro (fun x y => ?_) (fun x y => ?_)
      · change f (g (x + y)) - g (f (x + y)) = (f (g x) - g (f x)) + (f (g y) - g (f y))
        rw [hga, hfa, hfa, hga]
        abel
      · change f (g (x * y)) - g (f (x * y)) =
          x * (f (g y) - g (f y)) + (f (g x) - g (f x)) * y
        rw [hgm, hfm x y, hfa, hga, hfm, hfm, hgm, hgm]
        noncomm_ring
    · intro f x
      change f (f x) - f (f x) = 0
      exact sub_self _
    · intro f g x
      change f (g x) - g (f x) = -(g (f x) - f (g x))
      exact (neg_sub _ _).symm
    · intro f g h x hf hg hh
      obtain ⟨hfa0, _⟩ := hf
      obtain ⟨hga0, _⟩ := hg
      obtain ⟨hha0, _⟩ := hh
      have hfa : ∀ x y : A.car, f (x + y) = f x + f y := hfa0
      have hga : ∀ x y : A.car, g (x + y) = g x + g y := hga0
      have hha : ∀ x y : A.car, h (x + y) = h x + h y := hha0
      change (f (g (h x) - h (g x)) - (g (h (f x)) - h (g (f x)))) +
        ((g (h (f x) - f (h x)) - (h (f (g x)) - f (h (g x)))) +
          (h (f (g x) - g (f x)) - (f (g (h x)) - g (f (h x))))) = 0
      rw [hsub f hfa, hsub g hga, hsub h hha]
      abel
    · intro f a hf x
      obtain ⟨hfa0, hfm0⟩ := hf
      have hfa : ∀ x y : A.car, f (x + y) = f x + f y := hfa0
      have hfm : ∀ x y : A.car, f (x * y) = x * f y + f x * y := hfm0
      change f (a * x - x * a) - (a * f x - f x * a) = f a * x - x * f a
      rw [hsub f hfa, hfm, hfm]
      abel
    · intro f a hf ha x
      obtain ⟨_, hfm0⟩ := hf
      have hfm : ∀ x y : A.car, f (x * y) = x * f y + f x * y := hfm0
      have hc : ∀ x : A.car, a * x = x * a := ha
      change f a * x = x * f a
      have e1 := hfm a x
      rw [hc x, hfm x a, hc (f x)] at e1
      exact (add_right_cancel (e1.trans (add_comm _ _))).symm
    · intro a f ha hf
      obtain ⟨hfa0, hfm0⟩ := hf
      have hfa : ∀ x y : A.car, f (x + y) = f x + f y := hfa0
      have hfm : ∀ x y : A.car, f (x * y) = x * f y + f x * y := hfm0
      have hc : ∀ x : A.car, a * x = x * a := ha
      refine And.intro (fun x y => ?_) (fun x y => ?_)
      · change a * f (x + y) = a * f x + a * f y
        rw [hfa, mul_add]
      · change a * f (x * y) = x * (a * f y) + a * f x * y
        rw [hfm, mul_add, ← mul_assoc a x, hc x]
        noncomm_ring
    · intro a b ha x
      have hc : ∀ x : A.car, a * x = x * a := ha
      change a * (b * x - x * b) = a * b * x - x * (a * b)
      rw [mul_sub, ← mul_assoc a x b, hc x]
      noncomm_ring
    · intro f g a hf _ _ x
      obtain ⟨_, hfm0⟩ := hf
      have hfm : ∀ x y : A.car, f (x * y) = x * f y + f x * y := hfm0
      change f (a * g x) - a * g (f x) = f a * g x + a * (f (g x) - g (f x))
      rw [hfm]
      noncomm_ring
  · have hcomm : ∀ x y : DualNum, dualNumAlg.mul x y = dualNumAlg.mul y x := by
      rintro ⟨a, b⟩ ⟨c, d⟩
      change (⟨a * c, a * d + b * c⟩ : DualNum) = ⟨c * a, c * b + d * a⟩
      rw [DualNum.mk.injEq]
      constructor <;> ring
    have k8 : ∀ a x : DualNum, delta0 dualNumAlg a x = dualNumAlg.zero := by
      intro a x
      change dualNumAlg.add (dualNumAlg.mul a x) (dualNumAlg.neg (dualNumAlg.mul x a)) =
        dualNumAlg.zero
      rw [hcomm x a]
      exact dualNumAlg.add_neg_cancel _
    have hD : IsDer dualNumAlg eulerDer := by
      refine And.intro ?_ ?_
      · rintro ⟨a, b⟩ ⟨c, d⟩
        change (⟨0, b + d⟩ : DualNum) = ⟨0 + 0, b + d⟩
        rw [add_zero]
      · rintro ⟨a, b⟩ ⟨c, d⟩
        change (⟨0, a * d + b * c⟩ : DualNum) =
          ⟨a * 0 + 0 * c, (a * d + b * 0) + (0 * d + b * c)⟩
        rw [DualNum.mk.injEq]
        constructor <;> ring
    have hni : ¬ IsInnerDer dualNumAlg eulerDer := by
      rintro ⟨a, ha⟩
      have h := ha dualX
      rw [k8 a dualX] at h
      exact absurd (congrArg DualNum.b h) (by decide)
    unfold part3_witnesses
    refine ⟨fun x => hcomm dualX x, hD, hni,
      (hpart2 dualNumAlg).2.2.2.2.2.1 eulerDer hD, ?_, rfl, ?_, k8,
      Exists.intro dualE12 (fun _ => rfl), ?_⟩
    · intro h
      exact hni (((hpart2 dualNumAlg).2.2.2.2.2.2.2.2.2.2.1 eulerDer hD).mp h)
    · intro h
      exact absurd (congrArg (fun t : Mat2 DualNum => t.m11.b) h) (by decide)
    · intro h
      exact absurd (congrArg (fun t : Mat2 DualNum => t.m11.a) h) (by decide)
