import OMAStatements.S_mo_272861
import Mathlib

/-!
Pillar 1 is group algebra (we put a Mathlib `Group` structure on `C.G.carrier`): for `n = k p`
we have `theta(n)⁻¹ n = p²`, so `p²` normalizes `T`, hence `p ∈ T`.
Pillar 2: `tau ∘ rho = |W|`, `rho ∘ tau = sum over W`, and the retraction square transports it.
Pillar 3: monomial matrices; the Chern basis `c_1^(d-2j) c_2^j` has coefficients
`choose (d-2j) (i-j)`, giving a unitriangular matrix; an explicit trivial-action model for 3c.
-/

open OMA.S_mo_272861 in
theorem OMA.solution : type_of% @OMA.S_mo_272861.main := by
  have hKconj : ∀ (C : CartanPolarPair) (k t : C.G.carrier), C.theta k = k → C.theta t = t →
      C.theta (C.G.mul (C.G.mul k t) (C.G.inv k)) = C.G.mul (C.G.mul k t) (C.G.inv k) ∧
      C.theta (C.G.mul (C.G.mul (C.G.inv k) t) k) = C.G.mul (C.G.mul (C.G.inv k) t) k := by
    intro C k t hk ht
    let _ : Group C.G.carrier :=
      { mul := C.G.mul, one := C.G.one, inv := C.G.inv, mul_assoc := C.G.mul_assoc,
        one_mul := C.G.one_mul, mul_one := C.G.mul_one, inv_mul_cancel := C.G.inv_mul }
    have hθ : ∀ a b : C.G.carrier, C.theta (a * b) = C.theta a * C.theta b := C.theta_mul
    have hθinv : ∀ a : C.G.carrier, C.theta a⁻¹ = (C.theta a)⁻¹ := fun a =>
      map_inv (MonoidHom.mk' C.theta C.theta_mul) a
    constructor
    · show C.theta (k * t * k⁻¹) = k * t * k⁻¹
      simp only [hθ, hθinv, hk, ht]
    · show C.theta (k⁻¹ * t * k) = k⁻¹ * t * k
      simp only [hθ, hθinv, hk, ht]
  refine ⟨fun C => ?_, fun D => ?_, ?_⟩
  · -- Pillar 1
    let _ : Group C.G.carrier :=
      { mul := C.G.mul, one := C.G.one, inv := C.G.inv, mul_assoc := C.G.mul_assoc,
        one_mul := C.G.one_mul, mul_one := C.G.mul_one, inv_mul_cancel := C.G.inv_mul }
    have hθ : ∀ a b : C.G.carrier, C.theta (a * b) = C.theta a * C.theta b := C.theta_mul
    have hθinv : ∀ a : C.G.carrier, C.theta a⁻¹ = (C.theta a)⁻¹ := fun a =>
      map_inv (MonoidHom.mk' C.theta C.theta_mul) a
    have hNG : ∀ k, InNormK C k → InNormG C k := by
      rintro k ⟨hk, h⟩
      exact C.normK_preserves_T k hk (fun t ht hθt => ⟨(h t ⟨ht, hθt⟩).1.1, (h t ⟨ht, hθt⟩).2.1⟩)
    refine ⟨?_, hNG, ?_, ?_, ?_, ?_⟩
    · intro k1 p1 k2 p2 hk1 hp1 hk2 hp2 he
      have hk1' : C.theta k1 = k1 := hk1
      have hk2' : C.theta k2 = k2 := hk2
      have hp1θ : C.theta p1 = p1⁻¹ := C.inP_theta p1 hp1
      have hp2θ : C.theta p2 = p2⁻¹ := C.inP_theta p2 hp2
      have e1 : k1 * p1 = k2 * p2 := he
      have e2 : k1 * p1⁻¹ = k2 * p2⁻¹ := by
        have h := congrArg C.theta e1
        simp only [hθ, hk1', hk2', hp1θ, hp2θ] at h
        exact h
      have hsq : p1 * p1 = p2 * p2 := by
        have h3 : p1 * p1 = (k1 * p1⁻¹)⁻¹ * (k1 * p1) := by group
        rw [h3, e1, e2]
        group
      have hp : p1 = p2 := C.inP_sq_inj p1 p2 hp1 hp2 hsq
      subst hp
      exact ⟨mul_right_cancel e1, rfl⟩
    · intro k1 k2 hk1 hk2
      have hk1' : C.theta k1 = k1 := hk1.1
      have hk2' : C.theta k2 = k2 := hk2.1
      constructor
      · intro h
        exact h.1
      · intro h
        refine ⟨h, ?_⟩
        show C.theta (k1⁻¹ * k2) = k1⁻¹ * k2
        rw [hθ, hθinv, hk1', hk2']
    · intro n hn
      obtain ⟨k, p, hk, hp, rfl⟩ := C.polar_exists n
      have hk' : C.theta k = k := hk
      have hpθ : C.theta p = p⁻¹ := C.inP_theta p hp
      have hc1 : ∀ s, C.inT s → C.inT ((k * p⁻¹)⁻¹ * s * (k * p⁻¹)) := by
        intro s hs
        have h := C.inT_theta _ ((hn (C.theta s) (C.inT_theta s hs)).2 :
          C.inT ((k * p)⁻¹ * C.theta s * (k * p)))
        have e : C.theta ((k * p)⁻¹ * C.theta s * (k * p)) = (k * p⁻¹)⁻¹ * s * (k * p⁻¹) := by
          simp only [hθ, hθinv, C.theta_invol, hk', hpθ]
        rw [← e]
        exact h
      have hc2 : ∀ s, C.inT s → C.inT (k * p⁻¹ * s * (k * p⁻¹)⁻¹) := by
        intro s hs
        have h := C.inT_theta _ ((hn (C.theta s) (C.inT_theta s hs)).1 :
          C.inT (k * p * C.theta s * (k * p)⁻¹))
        have e : C.theta (k * p * C.theta s * (k * p)⁻¹) = k * p⁻¹ * s * (k * p⁻¹)⁻¹ := by
          simp only [hθ, hθinv, C.theta_invol, hk', hpθ]
        rw [← e]
        exact h
      have hpT : C.inT p := by
        refine C.pos_norm_in_T p hp (fun t ht => ⟨?_, ?_⟩)
        · have e3 : p * p * t * (p * p)⁻¹ = (k * p⁻¹)⁻¹ * (k * p * t * (k * p)⁻¹) * (k * p⁻¹) := by
            group
          show C.inT (p * p * t * (p * p)⁻¹)
          rw [e3]
          exact hc1 _ (hn t ht).1
        · have e4 : (p * p)⁻¹ * t * (p * p) = (k * p)⁻¹ * (k * p⁻¹ * t * (k * p⁻¹)⁻¹) * (k * p) := by
            group
          show C.inT ((p * p)⁻¹ * t * (p * p))
          rw [e4]
          exact (hn _ (hc2 t ht)).2
      have hpinv : C.inT p⁻¹ := C.inT_inv p hpT
      refine ⟨k, p, ⟨hk, fun t ht => ?_⟩, hp, hpT, rfl, ?_⟩
      · obtain ⟨htT, htK⟩ := ht
        have htK' : C.theta t = t := htK
        have hu : C.inT (p⁻¹ * t * p) := C.inT_mul _ _ (C.inT_mul _ _ hpinv htT) hpT
        have hv : C.inT (p * ((k * p)⁻¹ * t * (k * p)) * p⁻¹) :=
          C.inT_mul _ _ (C.inT_mul _ _ hpT (hn t htT).2) hpinv
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · have e : k * t * k⁻¹ = k * p * (p⁻¹ * t * p) * (k * p)⁻¹ := by group
          show C.inT (k * t * k⁻¹)
          rw [e]
          exact (hn _ hu).1
        · show C.theta (k * t * k⁻¹) = k * t * k⁻¹
          simp only [hθ, hθinv, hk', htK']
        · have e : k⁻¹ * t * k = p * ((k * p)⁻¹ * t * (k * p)) * p⁻¹ := by group
          show C.inT (k⁻¹ * t * k)
          rw [e]
          exact hv
        · show C.theta (k⁻¹ * t * k) = k⁻¹ * t * k
          simp only [hθ, hθinv, hk', htK']
      · have e : (k * p)⁻¹ * k = p⁻¹ := by group
        show C.inT ((k * p)⁻¹ * k)
        rw [e]
        exact hpinv
    · intro k1 k2 hk1 hk2
      obtain ⟨hk1K, h1⟩ := hk1
      obtain ⟨hk2K, h2⟩ := hk2
      have hk1' : C.theta k1 = k1 := hk1K
      have hk2' : C.theta k2 = k2 := hk2K
      refine ⟨?_, fun t ht => ⟨?_, ?_⟩⟩
      · show C.theta (k1 * k2) = k1 * k2
        rw [hθ, hk1', hk2']
      · show InTK C (k1 * k2 * t * (k1 * k2)⁻¹)
        rw [show k1 * k2 * t * (k1 * k2)⁻¹ = k1 * (k2 * t * k2⁻¹) * k1⁻¹ by group]
        exact (h1 _ (h2 t ht).1).1
      · show InTK C ((k1 * k2)⁻¹ * t * (k1 * k2))
        rw [show (k1 * k2)⁻¹ * t * (k1 * k2) = k2⁻¹ * (k1⁻¹ * t * k1) * k2 by group]
        exact (h2 _ (h1 t ht).2).2
    · intro n1 n2 k1 k2 _ _ _ hk2 h1 h2
      have hk2G := hNG k2 hk2
      show C.inT ((n1 * n2)⁻¹ * (k1 * k2))
      rw [show (n1 * n2)⁻¹ * (k1 * k2) = (n2⁻¹ * k2) * (k2⁻¹ * (n1⁻¹ * k1) * k2) by group]
      exact C.inT_mul _ _ h2 (hk2G _ h1).2
  · -- Pillar 2
    have hc : (D.WK.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := D.WK.card_pos; omega)
    have hsumc : ∀ (A : GradedQAlg) (d n : ℕ) (y : A.deg d),
        finSumQ (fun _ : Fin n => y) = A.smul d (n : ℚ) y := by
      intro A d n y
      induction n with
      | zero =>
        show A.zero d = A.smul d ((0 : ℕ) : ℚ) y
        rw [Nat.cast_zero, A.zero_smul]
      | succ n ih =>
        show A.add d (finSumQ (fun _ : Fin n => y)) y = A.smul d ((n + 1 : ℕ) : ℚ) y
        rw [ih, Nat.cast_succ, A.add_smul, A.one_smul]
    have hinv : ∀ d x, D.HBK.smul d (1 / (D.WK.card : ℚ)) (D.HBK.smul d (D.WK.card : ℚ) x) = x := by
      intro d x
      rw [← D.HBK.smul_mul, one_div_mul_cancel hc, D.HBK.one_smul]
    have hinj : ∀ d x1 x2, D.rhoK.toFun d x1 = D.rhoK.toFun d x2 → x1 = x2 := by
      intro d x1 x2 h
      rw [← hinv d x1, ← hinv d x2, ← D.tau_rho, ← D.tau_rho, h]
    have himage : ∀ d (y : D.HBTK.deg d), (∃ x, D.rhoK.toFun d x = y) ↔ IsWInvariant D.actK y := by
      intro d y
      constructor
      · rintro ⟨x, rfl⟩
        exact D.rho_inv d x
      · intro hy
        refine ⟨D.tau d (D.HBTK.smul d (1 / (D.WK.card : ℚ)) y), ?_⟩
        rw [D.tau_smul, D.rhoK.map_smul, D.rho_tau]
        have hfun : (fun w : Fin D.WK.card => D.actK.act d w y) = fun _ => y := funext hy
        rw [hfun, hsumc, ← D.HBTK.smul_mul, one_div_mul_cancel hc, D.HBTK.one_smul]
    refine ⟨hinj, himage, fun R => ⟨?_, ?_⟩⟩
    · intro d x1 x2 h
      have h1 : D.rhoK.toFun d (R.alphaG.toFun d x1) = D.rhoK.toFun d (R.alphaG.toFun d x2) := by
        rw [← R.comm_sq, ← R.comm_sq, h]
      have h2 := hinj d _ _ h1
      rw [← R.alphaG_left d x1, ← R.alphaG_left d x2, h2]
    · intro d y
      constructor
      · rintro ⟨x, rfl⟩ w
        rw [← R.alphaT_left d (R.actG.act d w (R.rhoG.toFun d x)), ← R.isoW_right w,
          R.alphaT_equiv, R.comm_sq, D.rho_inv d (R.alphaG.toFun d x) (R.isoWInv w), ← R.comm_sq,
          R.alphaT_left]
      · intro hy
        have hy' : IsWInvariant D.actK (R.alphaT.toFun d y) := fun w => by
          rw [← R.alphaT_equiv, hy (R.isoW w)]
        obtain ⟨x', hx'⟩ := (himage d _).2 hy'
        refine ⟨R.alphaGInv.toFun d x', ?_⟩
        rw [← R.alphaT_left d (R.rhoG.toFun d (R.alphaGInv.toFun d x')), R.comm_sq, R.alphaG_right,
          hx', R.alphaT_left]
  · -- Pillar 3
    have mext : ∀ a b : Monom2, a.swap = b.swap → a.d1 = b.d1 → a.d2 = b.d2 → a = b := by
      rintro ⟨s, x, y, _, _⟩ ⟨s', x', y', _, _⟩ h1 h2 h3
      obtain rfl : s = s' := h1
      obtain rfl : x = x' := h2
      obtain rfl : y = y' := h3
      rfl
    have hassoc : ∀ a b c : Monom2, monom2Mul (monom2Mul a b) c = monom2Mul a (monom2Mul b c) := by
      intro a b c
      rcases a with ⟨_ | _, x1, y1, _, _⟩ <;> rcases b with ⟨_ | _, x2, y2, _, _⟩ <;>
        rcases c with ⟨_ | _, x3, y3, _, _⟩ <;> apply mext <;> simp [monom2Mul] <;> ring
    have hone_mul : ∀ a : Monom2, monom2Mul monom2One a = a := by
      intro a
      apply mext <;> simp [monom2Mul, monom2One]
    have hmul_one : ∀ a : Monom2, monom2Mul a monom2One = a := by
      intro a
      apply mext <;> simp [monom2Mul, monom2One]
    have hinv_mul : ∀ a : Monom2, monom2Mul (monom2Inv a) a = monom2One := by
      intro a
      rcases a with ⟨_ | _, x, y, hx, hy⟩
      · exact mext _ _ (by simp [monom2Mul, monom2Inv, monom2One])
          (by simp [monom2Mul, monom2Inv, monom2One, hx]) (by simp [monom2Mul, monom2Inv, monom2One, hy])
      · exact mext _ _ (by simp [monom2Mul, monom2Inv, monom2One])
          (by simp [monom2Mul, monom2Inv, monom2One, hy]) (by simp [monom2Mul, monom2Inv, monom2One, hx])
    have hmul_inv : ∀ a : Monom2, monom2Mul a (monom2Inv a) = monom2One := by
      intro a
      rcases a with ⟨_ | _, x, y, hx, hy⟩
      · exact mext _ _ (by simp [monom2Mul, monom2Inv, monom2One])
          (by simp [monom2Mul, monom2Inv, monom2One, hx]) (by simp [monom2Mul, monom2Inv, monom2One, hy])
      · exact mext _ _ (by simp [monom2Mul, monom2Inv, monom2One])
          (by simp [monom2Mul, monom2Inv, monom2One, hx]) (by simp [monom2Mul, monom2Inv, monom2One, hy])
    have hθmul : ∀ a b : Monom2,
        monom2Theta (monom2Mul a b) = monom2Mul (monom2Theta a) (monom2Theta b) := by
      intro a b
      rcases a with ⟨_ | _, _, _, _, _⟩ <;> apply mext <;> simp [monom2Mul, monom2Theta] <;> ring
    have hθinvol : ∀ a : Monom2, monom2Theta (monom2Theta a) = a := by
      intro a
      apply mext <;> simp [monom2Theta]
    have hsgn : ∀ z : ℚ, (if 0 < z then (1 : ℚ) else -1) ≠ 0 := by
      intro z
      split_ifs <;> norm_num
    have hsinv : ∀ z : ℚ, (if 0 < z then (1 : ℚ) else -1)⁻¹ = if 0 < z then 1 else -1 := by
      intro z
      split_ifs <;> norm_num
    have habs : ∀ z : ℚ, z = (if 0 < z then (1 : ℚ) else -1) * |z| := by
      intro z
      split_ifs with h
      · rw [abs_of_pos h, one_mul]
      · rw [abs_of_nonpos (not_lt.mp h)]
        ring
    let C3 : CartanPolarPair :=
      { G := { carrier := Monom2, one := monom2One, mul := monom2Mul, inv := monom2Inv,
               mul_assoc := hassoc, one_mul := hone_mul, mul_one := hmul_one,
               inv_mul := hinv_mul, mul_inv := hmul_inv }
        theta := monom2Theta
        theta_mul := hθmul
        theta_invol := hθinvol
        inP := fun p => p.swap = false ∧ 0 < p.d1 ∧ 0 < p.d2
        inP_one := ⟨rfl, zero_lt_one, zero_lt_one⟩
        inP_theta := fun p hp => mext _ _ rfl (by simp [monom2Theta, monom2Inv, hp.1])
          (by simp [monom2Theta, monom2Inv, hp.1])
        inP_sq_inj := fun p q hp hq h => by
          rcases p with ⟨_ | _, x, y, _, _⟩ <;> rcases q with ⟨_ | _, x', y', _, _⟩
          · have hx : 0 < x := hp.2.1
            have hy : 0 < y := hp.2.2
            have hx' : 0 < x' := hq.2.1
            have hy' : 0 < y' := hq.2.2
            have h1 : x * x = x' * x' := congrArg Monom2.d1 h
            have h2 : y * y = y' * y' := congrArg Monom2.d2 h
            exact mext _ _ rfl (by nlinarith) (by nlinarith)
          · exact Bool.noConfusion (hq.1 : true = false)
          · exact Bool.noConfusion (hp.1 : true = false)
          · exact Bool.noConfusion (hp.1 : true = false)
        polar_exists := fun g => by
          rcases g with ⟨_ | _, x, y, hx, hy⟩
          · exact ⟨⟨false, if 0 < x then 1 else -1, if 0 < y then 1 else -1, hsgn x, hsgn y⟩,
              ⟨false, |x|, |y|, abs_ne_zero.mpr hx, abs_ne_zero.mpr hy⟩,
              mext _ _ rfl (hsinv x) (hsinv y), ⟨rfl, abs_pos.mpr hx, abs_pos.mpr hy⟩,
              mext _ _ rfl (habs x) (habs y)⟩
          · exact ⟨⟨true, if 0 < x then 1 else -1, if 0 < y then 1 else -1, hsgn x, hsgn y⟩,
              ⟨false, |y|, |x|, abs_ne_zero.mpr hy, abs_ne_zero.mpr hx⟩,
              mext _ _ rfl (hsinv x) (hsinv y), ⟨rfl, abs_pos.mpr hy, abs_pos.mpr hx⟩,
              mext _ _ rfl (habs x) (habs y)⟩
        inT := fun g => g.swap = false
        inT_one := rfl
        inT_mul := fun a b ha hb => by
          simp [show a.swap = false from ha, show b.swap = false from hb, monom2Mul]
        inT_inv := fun _ ha => ha
        inT_theta := fun _ ht => ht
        normK_preserves_T := fun k _ _ t ht =>
          ⟨by simp [show t.swap = false from ht, monom2Mul, monom2Inv],
            by simp [show t.swap = false from ht, monom2Mul, monom2Inv]⟩
        pos_norm_in_T := fun _ hp _ => hp.1 }
    have hsθ : monom2Theta monom2Swap = monom2Swap :=
      mext _ _ rfl (by simp [monom2Theta, monom2Swap]) (by simp [monom2Theta, monom2Swap])
    -- finite sums
    have hS : ∀ (n : ℕ) (f : Fin n → ℚ), finSumRat f = ∑ i, f i := by
      intro n
      induction n with
      | zero =>
        intro f
        rw [Fin.sum_univ_zero]
        rfl
      | succ n ih =>
        intro f
        rw [Fin.sum_univ_castSucc, ← ih]
        rfl
    have hsingle : ∀ (n m : ℕ) (F : ℕ → ℚ), (∀ j, n ≤ j → F j = 0) →
        ∑ i : Fin n, (if i.val = m then F i.val else 0) = F m := by
      intro n m F hF
      by_cases hm : m < n
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro b _ hb
          have hbm : ¬ (b.val = m) := fun h => hb (Fin.ext h)
          rw [if_neg hbm]
        · intro h
          exact absurd (Finset.mem_univ _) h
      · rw [hF m (by omega)]
        apply Finset.sum_eq_zero
        intro i _
        have hi : ¬ (i.val = m) := by
          have := i.isLt
          omega
        rw [if_neg hi]
    have CP : ∀ (a : ℕ) (i : Fin (a + 1)), poly2C1Pow a i = (Nat.choose a i.val : ℚ) := by
      intro a
      induction a with
      | zero =>
        intro i
        have h := i.isLt
        have hi : i.val = 0 := by omega
        show (1 : ℚ) = ((Nat.choose 0 i.val : ℕ) : ℚ)
        rw [hi, Nat.choose_self, Nat.cast_one]
      | succ a ih =>
        intro kk
        obtain ⟨k, hk⟩ := kk
        have hF0 : ∀ j, a + 1 ≤ j → (Nat.choose a j : ℚ) = 0 := fun j hj => by
          rw [Nat.choose_eq_zero_of_lt (show a < j by omega), Nat.cast_zero]
        have hterm : ∀ i : Fin (a + 1),
            (if h : i.val ≤ k ∧ k - i.val < 1 + 1 then poly2C1Pow a i * poly2C1 ⟨k - i.val, h.2⟩
              else 0) =
            (if i.val = k then (Nat.choose a i.val : ℚ) else 0) +
              (if i.val + 1 = k then (Nat.choose a i.val : ℚ) else 0) := by
          intro i
          rw [ih i]
          by_cases h1 : i.val = k
          · rw [dif_pos (show i.val ≤ k ∧ k - i.val < 1 + 1 by omega), if_pos h1,
              if_neg (show ¬ (i.val + 1 = k) by omega)]
            show (Nat.choose a i.val : ℚ) * 1 = (Nat.choose a i.val : ℚ) + 0
            ring
          · by_cases h2 : i.val + 1 = k
            · rw [dif_pos (show i.val ≤ k ∧ k - i.val < 1 + 1 by omega), if_neg h1, if_pos h2]
              show (Nat.choose a i.val : ℚ) * 1 = 0 + (Nat.choose a i.val : ℚ)
              ring
            · rw [dif_neg (show ¬ (i.val ≤ k ∧ k - i.val < 1 + 1) by omega)]
              simp [h1, h2]
        show finSumRat (fun i : Fin (a + 1) =>
            if h : i.val ≤ k ∧ k - i.val < 1 + 1 then poly2C1Pow a i * poly2C1 ⟨k - i.val, h.2⟩
              else 0) = (Nat.choose (a + 1) k : ℚ)
        rw [hS, Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib,
          hsingle (a + 1) k (fun j => (Nat.choose a j : ℚ)) hF0]
        cases k with
        | zero => simp
        | succ k' =>
          simp only [Nat.add_right_cancel_iff]
          rw [hsingle (a + 1) k' (fun j => (Nat.choose a j : ℚ)) hF0, Nat.choose_succ_succ,
            Nat.cast_add]
          ring
    have hC2 : ∀ (d : ℕ) (f : HomogPoly2 d) (k : ℕ) (hk : k < d + 2 + 1),
        poly2MulC2 f ⟨k, hk⟩ = if h : 1 ≤ k ∧ k - 1 < d + 1 then f ⟨k - 1, h.2⟩ else 0 := by
      intro d f k hk
      show finSumRat (fun i : Fin (d + 1) =>
          if h : i.val ≤ k ∧ k - i.val < 2 + 1 then f i * poly2C2 ⟨k - i.val, h.2⟩ else 0) = _
      have hterm : ∀ i : Fin (d + 1),
          (if h : i.val ≤ k ∧ k - i.val < 2 + 1 then f i * poly2C2 ⟨k - i.val, h.2⟩ else 0) =
          if i.val + 1 = k then f i else 0 := by
        intro i
        by_cases h1 : i.val + 1 = k
        · rw [dif_pos (show i.val ≤ k ∧ k - i.val < 2 + 1 by omega), if_pos h1]
          show f i * (if k - i.val = 1 then 1 else 0) = f i
          rw [if_pos (show k - i.val = 1 by omega), mul_one]
        · rw [if_neg h1]
          by_cases h2 : i.val ≤ k ∧ k - i.val < 2 + 1
          · rw [dif_pos h2]
            show f i * (if k - i.val = 1 then 1 else 0) = 0
            rw [if_neg (show ¬ (k - i.val = 1) by omega), mul_zero]
          · rw [dif_neg h2]
      rw [hS, Finset.sum_congr rfl (fun i _ => hterm i)]
      by_cases h : 1 ≤ k ∧ k - 1 < d + 1
      · rw [dif_pos h, Finset.sum_eq_single ⟨k - 1, h.2⟩]
        · exact if_pos (show k - 1 + 1 = k by omega)
        · intro j _ hj
          have hjk : ¬ (j.val + 1 = k) := fun hc => hj (Fin.ext (show j.val = k - 1 by omega))
          rw [if_neg hjk]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · rw [dif_neg h]
        apply Finset.sum_eq_zero
        intro i _
        have hik : ¬ (i.val + 1 = k) := by
          have := i.isLt
          omega
        rw [if_neg hik]
    have CF : ∀ (b a : ℕ) (i : Fin (a + 2 * b + 1)),
        poly2ChernMonom a b i = if b ≤ i.val then (Nat.choose a (i.val - b) : ℚ) else 0 := by
      intro b
      induction b with
      | zero =>
        intro a i
        show poly2C1Pow a i = _
        rw [CP]
        simp
      | succ b ih =>
        intro a i
        obtain ⟨i, hi⟩ := i
        show poly2MulC2 (poly2ChernMonom a b) ⟨i, hi⟩ = _
        rw [hC2]
        by_cases h1 : 1 ≤ i ∧ i - 1 < a + 2 * b + 1
        · rw [dif_pos h1, ih a ⟨i - 1, h1.2⟩]
          show (if b ≤ i - 1 then (Nat.choose a (i - 1 - b) : ℚ) else 0) =
            if b + 1 ≤ i then (Nat.choose a (i - (b + 1)) : ℚ) else 0
          by_cases h2 : b + 1 ≤ i
          · rw [if_pos (show b ≤ i - 1 by omega), if_pos h2, show i - 1 - b = i - (b + 1) by omega]
          · rw [if_neg (show ¬ (b ≤ i - 1) by omega), if_neg h2]
        · rw [dif_neg h1]
          show (0 : ℚ) = if b + 1 ≤ i then (Nat.choose a (i - (b + 1)) : ℚ) else 0
          by_cases h2 : b + 1 ≤ i
          · rw [if_pos h2, Nat.choose_eq_zero_of_lt (show a < i - (b + 1) by omega), Nat.cast_zero]
          · rw [if_neg h2]
    have hB : ∀ (d : ℕ) (j : Fin (d / 2 + 1)) (i : Fin (d + 1)), chernBasisInPoly2 d j i =
        if j.val ≤ i.val then (Nat.choose (d - 2 * j.val) (i.val - j.val) : ℚ) else 0 :=
      fun d j i => CF j.val (d - 2 * j.val)
        ⟨i.val, by have := i.isLt; have := j.isLt; omega⟩
    have hBsym : ∀ (d : ℕ) (j : Fin (d / 2 + 1)) (i : Fin (d + 1)),
        chernBasisInPoly2 d j ⟨d - i.val, by have := i.isLt; omega⟩ = chernBasisInPoly2 d j i := by
      intro d j i
      have hj := j.isLt
      have hi := i.isLt
      rw [hB, hB]
      show (if j.val ≤ d - i.val then (Nat.choose (d - 2 * j.val) (d - i.val - j.val) : ℚ) else 0) =
        if j.val ≤ i.val then (Nat.choose (d - 2 * j.val) (i.val - j.val) : ℚ) else 0
      by_cases h1 : j.val ≤ d - i.val <;> by_cases h2 : j.val ≤ i.val
      · rw [if_pos h1, if_pos h2, show d - i.val - j.val = (d - 2 * j.val) - (i.val - j.val) by omega,
          Nat.choose_symm (show i.val - j.val ≤ d - 2 * j.val by omega)]
      · rw [if_pos h1, if_neg h2,
          Nat.choose_eq_zero_of_lt (show d - 2 * j.val < d - i.val - j.val by omega), Nat.cast_zero]
      · rw [if_neg h1, if_pos h2,
          Nat.choose_eq_zero_of_lt (show d - 2 * j.val < i.val - j.val by omega), Nat.cast_zero]
      · rw [if_neg h1, if_neg h2]
    have hsym : ∀ (d : ℕ) (p : ChernPoly2 d), poly2Swap (chernSplit d p) = chernSplit d p := by
      intro d p
      funext i
      show finSumRat (fun j => p j * chernBasisInPoly2 d j ⟨d - i.val, by have := i.isLt; omega⟩) =
        finSumRat (fun j => p j * chernBasisInPoly2 d j i)
      congr 1
      funext j
      rw [hBsym]
    -- 3c data
    let Z2 : FinGrp :=
      { card := 2, card_pos := by decide, one := 0, mul := fun a b => a + b, inv := fun a => -a,
        mul_assoc := by decide, one_mul := by decide, mul_one := by decide,
        inv_mul := by decide, mul_inv := by decide }
    let Apoly : GradedQAlg :=
      { deg := HomogPoly2
        zero := fun _ => 0
        add := fun _ x y => x + y
        neg := fun _ x => -x
        smul := fun _ q x => q • x
        one := fun _ => 1
        mul := fun x y => poly2Mul x y
        add_comm := fun _ x y => add_comm x y
        add_assoc := fun _ x y z => add_assoc x y z
        zero_add := fun _ x => zero_add x
        add_neg_cancel := fun _ x => add_neg_cancel x
        smul_add := fun _ q x y => smul_add q x y
        add_smul := fun _ q r x => add_smul q r x
        smul_mul := fun _ q r x => mul_smul q r x
        one_smul := fun _ x => one_smul ℚ x
        zero_smul := fun _ x => zero_smul ℚ x }
    let triv : ∀ (W : FinGrp) (A : GradedQAlg), GradedWAction W A := fun _ _ =>
      { act := fun _ _ x => x
        act_one := fun _ _ => rfl
        act_mul := fun _ _ _ _ => rfl
        act_add := fun _ _ _ _ => rfl
        act_smul := fun _ _ _ _ => rfl
        act_zero := fun _ _ => rfl }
    let idH : ∀ (A : GradedQAlg), GradedQAlgHom A A := fun _ =>
      { toFun := fun _ x => x
        map_zero := fun _ => rfl
        map_add := fun _ _ _ => rfl
        map_smul := fun _ _ _ => rfl
        map_one := rfl
        map_mul := fun _ _ => rfl }
    let D3 : CompactTransferData :=
      { WK := Z2
        HBK := Apoly
        HBTK := Apoly
        actK := triv Z2 Apoly
        rhoK := idH Apoly
        tau := fun d y => Apoly.add d y y
        tau_smul := fun d q y => (Apoly.smul_add d q y y).symm
        tau_rho := fun d x => by
          show Apoly.add d x x = Apoly.smul d ((2 : ℕ) : ℚ) x
          rw [show ((2 : ℕ) : ℚ) = 1 + 1 by norm_num, Apoly.add_smul, Apoly.one_smul]
        rho_tau := fun d y => by
          show Apoly.add d y y = Apoly.add d (Apoly.add d (Apoly.zero d) y) y
          rw [Apoly.zero_add]
        rho_inv := fun _ _ _ => rfl }
    let R3 : ReductiveRetraction D3 :=
      { WG := Z2
        HBG := Apoly
        HBT := Apoly
        actG := triv Z2 Apoly
        rhoG := idH Apoly
        isoW := fun w => w
        isoWInv := fun w => w
        isoW_left := fun _ => rfl
        isoW_right := fun _ => rfl
        alphaG := idH Apoly
        alphaGInv := idH Apoly
        alphaG_left := fun _ _ => rfl
        alphaG_right := fun _ _ => rfl
        alphaT := idH Apoly
        alphaTInv := idH Apoly
        alphaT_left := fun _ _ => rfl
        alphaT_right := fun _ _ => rfl
        comm_sq := fun _ _ => rfl
        alphaT_equiv := fun _ _ _ => rfl }
    refine ⟨⟨C3, rfl, rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl, rfl, ⟨?_, ?_⟩, ?_⟩,
      fun d => ?_, ⟨D3, R3, rfl, rfl, rfl⟩⟩
    · exact hsθ
    · intro t ht
      have hts : Monom2.swap t = false := ht.1
      have htθ : monom2Theta t = t := ht.2
      refine ⟨⟨?_, (hKconj C3 monom2Swap t hsθ htθ).1⟩, ⟨?_, (hKconj C3 monom2Swap t hsθ htθ).2⟩⟩
      · show Monom2.swap (monom2Mul (monom2Mul monom2Swap t) (monom2Inv monom2Swap)) = false
        simp [hts, monom2Mul, monom2Inv, monom2Swap]
      · show Monom2.swap (monom2Mul (monom2Mul (monom2Inv monom2Swap) t) monom2Swap) = false
        simp [hts, monom2Mul, monom2Inv, monom2Swap]
    · intro h
      exact Bool.noConfusion (h : true = false)
    · -- 3b
      let M : Matrix (Fin (d / 2 + 1)) (Fin (d / 2 + 1)) ℚ :=
        Matrix.of fun i j => chernBasisInPoly2 d j ⟨i.val, by have := i.isLt; omega⟩
      have hMv : ∀ (p : ChernPoly2 d) (i : Fin (d / 2 + 1)),
          chernSplit d p ⟨i.val, by have := i.isLt; omega⟩ = M.mulVec p i := by
        intro p i
        show finSumRat (fun j => p j * chernBasisInPoly2 d j ⟨i.val, by have := i.isLt; omega⟩) =
          ∑ j, M i j * p j
        rw [hS]
        exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
      have hlow : M.IsLowerTriangular := by
        intro i j hij
        have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
        have hv := Fin.lt_def.mp hij'
        show chernBasisInPoly2 d j ⟨i.val, _⟩ = 0
        rw [hB]
        show (if j.val ≤ i.val then (Nat.choose (d - 2 * j.val) (i.val - j.val) : ℚ) else 0) = 0
        rw [if_neg (show ¬ (j.val ≤ i.val) by omega)]
      have hdiag : ∀ i, M i i = 1 := by
        intro i
        show chernBasisInPoly2 d i ⟨i.val, _⟩ = 1
        rw [hB]
        show (if i.val ≤ i.val then (Nat.choose (d - 2 * i.val) (i.val - i.val) : ℚ) else 0) = 1
        rw [if_pos (le_refl _), Nat.sub_self, Nat.choose_zero_right, Nat.cast_one]
      have hdet : M.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular M hlow]
        exact Finset.prod_eq_one (fun i _ => hdiag i)
      have hU : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr (by rw [hdet]; exact isUnit_one)
      refine ⟨fun p1 p2 h => ?_, fun f => ⟨?_, fun hf => ?_⟩⟩
      · apply Matrix.mulVec_injective_iff_isUnit.mpr hU
        funext i
        rw [← hMv p1 i, ← hMv p2 i, h]
      · rintro ⟨p, rfl⟩
        exact hsym d p
      · obtain ⟨p, hp⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hU
          (fun i => f ⟨i.val, by have := i.isLt; omega⟩)
        refine ⟨p, funext fun i => ?_⟩
        by_cases hi : i.val ≤ d / 2
        · have h1 := hMv p ⟨i.val, by omega⟩
          rw [hp] at h1
          exact h1
        · have h1 := hMv p ⟨d - i.val, by omega⟩
          rw [hp] at h1
          have h2 := congrFun (hsym d p) i
          have h3 := congrFun hf i
          rw [← h2, ← h3]
          exact h1
