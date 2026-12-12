import OMAStatements.S_mo_460860
import Mathlib

/-!
Parts 1 and 2: we put the `CommRing` structure given by the operations on `R`, restate
goals in ring notation (definitional unfolding) and use `ring` / `linear_combination`
together with the unit-modulus equations and the rules for `conj`.
Part 3: the numerical claims are checked by `decide`. For the last claim we map `ℤ × ℤ`
to the Gaussian integers. A torus relation `D₁ U D₂ = q₁ q₂ conj U` multiplies the
Jarlskog invariant by `q₁⁴ q₂⁴` on both sides, so `J U = J (conj U)`, which is false.
Part 4: elementary algebra in a domain, parity, a telescoping sum, and finite checks.
-/

open OMA.S_mo_460860 in
theorem OMA.solution : type_of% @OMA.S_mo_460860.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  -- Part 1
  · intro R radd rmul rneg conj rzero rone hR N U hU
    obtain ⟨h_aa, h_ac, h_za, h_na, h_ma, h_mc, h_om, h_ld, -, c_mul, -, -, -, c_cc⟩ := hR
    have hadd0 : ∀ a, radd a rzero = a := fun a => by rw [h_ac]; exact h_za a
    have hmul1 : ∀ a, rmul a rone = a := fun a => by rw [h_mc]; exact h_om a
    have hrd : ∀ a b c, rmul (radd a b) c = radd (rmul a c) (rmul b c) := fun a b c => by
      rw [h_mc (radd a b) c, h_ld, h_mc c a, h_mc c b]
    have han : ∀ a, radd a (rneg a) = rzero := fun a => by rw [h_ac]; exact h_na a
    have hmz : ∀ a, rmul a rzero = rzero := fun a => by
      calc rmul a rzero
          = radd (radd (rmul a rzero) (rmul a rzero)) (rneg (rmul a rzero)) := by
            rw [h_aa, han, hadd0]
        _ = radd (rmul a rzero) (rneg (rmul a rzero)) := by rw [← h_ld, h_za]
        _ = rzero := han _
    have hzm : ∀ a, rmul rzero a = rzero := fun a => by rw [h_mc]; exact hmz a
    let _ : CommRing R :=
      { add := radd, zero := rzero, neg := rneg, mul := rmul, one := rone,
        add_assoc := h_aa, zero_add := h_za, add_zero := hadd0, add_comm := h_ac,
        mul_assoc := h_ma, one_mul := h_om, mul_one := hmul1, left_distrib := h_ld,
        right_distrib := hrd, zero_mul := hzm, mul_zero := hmz, mul_comm := h_mc,
        neg_add_cancel := h_na,
        nsmul := @nsmulRec R ⟨rzero⟩ ⟨radd⟩,
        zsmul := @zsmulRec R ⟨rzero⟩ ⟨radd⟩ ⟨rneg⟩ (@nsmulRec R ⟨rzero⟩ ⟨radd⟩) }
    have cm : ∀ x y : R, conj (x * y) = conj x * conj y := c_mul
    have ccj : ∀ x : R, conj (conj x) = x := c_cc
    refine ⟨fun d₁ d₂ h1 h2 => ⟨fun i j => ?_, fun i₁ i₂ j₁ j₂ => ?_⟩, fun i => ?_, fun j => ?_,
      fun i j => ?_, fun i₁ i₂ j₁ j₂ => ?_⟩
    · have e1 : d₁ i * conj (d₁ i) = 1 := h1 i
      have e2 : d₂ j * conj (d₂ j) = 1 := h2 j
      show (d₁ i * U i j * d₂ j) * conj (d₁ i * U i j * d₂ j) = U i j * conj (U i j)
      rw [cm, cm]
      linear_combination (U i j * conj (U i j) * (d₂ j * conj (d₂ j))) * e1 +
        (U i j * conj (U i j)) * e2
    · have eA : d₁ i₁ * conj (d₁ i₁) = 1 := h1 i₁
      have eB : d₁ i₂ * conj (d₁ i₂) = 1 := h1 i₂
      have eC : d₂ j₁ * conj (d₂ j₁) = 1 := h2 j₁
      have eD : d₂ j₂ * conj (d₂ j₂) = 1 := h2 j₂
      show (d₁ i₁ * U i₁ j₁ * d₂ j₁) * (d₁ i₂ * U i₂ j₂ * d₂ j₂) *
          (conj (d₁ i₁ * U i₁ j₂ * d₂ j₂) * conj (d₁ i₂ * U i₂ j₁ * d₂ j₁)) =
        U i₁ j₁ * U i₂ j₂ * (conj (U i₁ j₂) * conj (U i₂ j₁))
      simp only [cm]
      linear_combination
        (U i₁ j₁ * U i₂ j₂ * (conj (U i₁ j₂) * conj (U i₂ j₁)) * (d₁ i₂ * conj (d₁ i₂)) *
          (d₂ j₁ * conj (d₂ j₁)) * (d₂ j₂ * conj (d₂ j₂))) * eA +
        (U i₁ j₁ * U i₂ j₂ * (conj (U i₁ j₂) * conj (U i₂ j₁)) *
          (d₂ j₁ * conj (d₂ j₁)) * (d₂ j₂ * conj (d₂ j₂))) * eB +
        (U i₁ j₁ * U i₂ j₂ * (conj (U i₁ j₂) * conj (U i₂ j₁)) * (d₂ j₂ * conj (d₂ j₂))) * eC +
        (U i₁ j₁ * U i₂ j₂ * (conj (U i₁ j₂) * conj (U i₂ j₁))) * eD
    · have h := hU.1 i i
      rw [if_pos rfl] at h
      exact h
    · have e : (fun i => modSqMat rmul conj U i j) = (fun k => rmul (conj (U k j)) (U k j)) :=
        funext fun k => h_mc _ _
      rw [e]
      have h := hU.2 j j
      rw [if_pos rfl] at h
      exact h
    · show conj (U i j) * conj (conj (U i j)) = U i j * conj (U i j)
      rw [ccj]
      ring
    · show conj (U i₁ j₁) * conj (U i₂ j₂) * (conj (conj (U i₁ j₂)) * conj (conj (U i₂ j₁))) =
        conj (U i₁ j₁ * U i₂ j₂ * (conj (U i₁ j₂) * conj (U i₂ j₁)))
      simp only [cm]
  -- Part 2
  · intro R radd rmul rneg conj rzero rone hR
    obtain ⟨h_aa, h_ac, h_za, h_na, h_ma, h_mc, h_om, h_ld, -, c_mul, c_neg, -, -, c_cc⟩ := hR
    have hadd0 : ∀ a, radd a rzero = a := fun a => by rw [h_ac]; exact h_za a
    have hmul1 : ∀ a, rmul a rone = a := fun a => by rw [h_mc]; exact h_om a
    have hrd : ∀ a b c, rmul (radd a b) c = radd (rmul a c) (rmul b c) := fun a b c => by
      rw [h_mc (radd a b) c, h_ld, h_mc c a, h_mc c b]
    have han : ∀ a, radd a (rneg a) = rzero := fun a => by rw [h_ac]; exact h_na a
    have hmz : ∀ a, rmul a rzero = rzero := fun a => by
      calc rmul a rzero
          = radd (radd (rmul a rzero) (rmul a rzero)) (rneg (rmul a rzero)) := by
            rw [h_aa, han, hadd0]
        _ = radd (rmul a rzero) (rneg (rmul a rzero)) := by rw [← h_ld, h_za]
        _ = rzero := han _
    have hzm : ∀ a, rmul rzero a = rzero := fun a => by rw [h_mc]; exact hmz a
    let _ : CommRing R :=
      { add := radd, zero := rzero, neg := rneg, mul := rmul, one := rone,
        add_assoc := h_aa, zero_add := h_za, add_zero := hadd0, add_comm := h_ac,
        mul_assoc := h_ma, one_mul := h_om, mul_one := hmul1, left_distrib := h_ld,
        right_distrib := hrd, zero_mul := hzm, mul_zero := hmz, mul_comm := h_mc,
        neg_add_cancel := h_na,
        nsmul := @nsmulRec R ⟨rzero⟩ ⟨radd⟩,
        zsmul := @zsmulRec R ⟨rzero⟩ ⟨radd⟩ ⟨rneg⟩ (@nsmulRec R ⟨rzero⟩ ⟨radd⟩) }
    have cm : ∀ x y : R, conj (x * y) = conj x * conj y := c_mul
    have cneg : ∀ x : R, conj (-x) = -conj x := c_neg
    have ccj : ∀ x : R, conj (conj x) = x := c_cc
    refine ⟨fun a b hab => ?_, fun a₁ b₁ a₂ b₂ z w hz hw ha hb => ?_⟩
    · have hab' : a * conj a + b * conj b = 1 := hab
      refine ⟨⟨fun i j => ?_, fun i j => ?_⟩, ?_⟩
      · fin_cases i <;> fin_cases j
        · show (0 + a * conj a) + -conj b * conj (-conj b) = 1
          rw [cneg, ccj]
          linear_combination hab'
        · show (0 + a * conj b) + -conj b * conj (conj a) = 0
          rw [ccj]
          ring
        · show (0 + b * conj a) + conj a * conj (-conj b) = 0
          rw [cneg, ccj]
          ring
        · show (0 + b * conj b) + conj a * conj (conj a) = 1
          rw [ccj]
          linear_combination hab'
      · fin_cases i <;> fin_cases j
        · show (0 + conj a * a) + conj b * b = 1
          linear_combination hab'
        · show (0 + conj a * -conj b) + conj b * conj a = 0
          ring
        · show (0 + conj (-conj b) * a) + conj (conj a) * b = 0
          rw [cneg, ccj, ccj]
          ring
        · show (0 + conj (-conj b) * -conj b) + conj (conj a) * conj a = 1
          rw [cneg, ccj, ccj]
          linear_combination hab'
      · show a * conj a * (conj (-conj b) * conj b) = -(a * conj a * (b * conj b))
        rw [cneg, ccj]
        ring
    · have hz' : z * conj z = 1 := hz
      have hw' : w * conj w = 1 := hw
      have ha' : z * a₁ * w = a₂ := ha
      have hb' : conj z * b₁ * w = b₂ := hb
      intro _ _
      refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_⟩
      · fin_cases i
        · show z * conj z = 1
          exact hz'
        · show conj z * conj (conj z) = 1
          rw [ccj]
          linear_combination hz'
      · fin_cases i
        · show w * conj w = 1
          exact hw'
        · show conj w * conj (conj w) = 1
          rw [ccj]
          linear_combination hw'
      · fin_cases i <;> fin_cases j
        · show z * a₁ * w = a₂
          exact ha'
        · show z * -conj b₁ * conj w = -conj b₂
          rw [← hb', cm, cm, ccj]
          ring
        · show conj z * b₁ * w = b₂
          exact hb'
        · show conj z * conj a₁ * conj w = conj a₂
          rw [← ha', cm, cm]
  -- Part 3
  · refine ⟨?_, ?_, by decide, ?_, by decide, by decide, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · rintro ⟨q₁, q₂, d₁, d₂, hq1, hq2, hn1, hn2, hact⟩
      let φ : ℤ × ℤ → ℤ√(-1) := fun x => ⟨x.1, x.2⟩
      have hφm : ∀ x y : ℤ × ℤ, φ (giMul x y) = φ x * φ y := fun x y =>
        Zsqrtd.ext (by show x.1 * y.1 - x.2 * y.2 = x.1 * y.1 + (-1) * x.2 * y.2; ring) rfl
      have hφc : ∀ x y : ℤ × ℤ, giConj (giMul x y) = giMul (giConj x) (giConj y) := fun x y =>
        Prod.ext (by show x.1 * y.1 - x.2 * y.2 = x.1 * y.1 - (-x.2) * (-y.2); ring)
          (by show -(x.1 * y.2 + x.2 * y.1) = x.1 * (-y.2) + (-x.2) * y.1; ring)
      have hQc : φ (giConj (q₁ * q₂, 0)) = φ (q₁ * q₂, 0) := by
        show (⟨q₁ * q₂, -0⟩ : ℤ√(-1)) = ⟨q₁ * q₂, 0⟩
        rw [neg_zero]
      have h00 : φ (giMul (giMul (d₁ 0) (u9Mat 0 0)) (d₂ 0)) =
          φ (giMul (q₁ * q₂, 0) (giConj (u9Mat 0 0))) := congrArg φ (hact 0 0)
      have h11 : φ (giMul (giMul (d₁ 1) (u9Mat 1 1)) (d₂ 1)) =
          φ (giMul (q₁ * q₂, 0) (giConj (u9Mat 1 1))) := congrArg φ (hact 1 1)
      have h01 : giMul (giMul (d₁ 0) (u9Mat 0 1)) (d₂ 1) =
          giMul (q₁ * q₂, 0) (giConj (u9Mat 0 1)) := hact 0 1
      have h10 : giMul (giMul (d₁ 1) (u9Mat 1 0)) (d₂ 0) =
          giMul (q₁ * q₂, 0) (giConj (u9Mat 1 0)) := hact 1 0
      have h01c : φ (giConj (giMul (giMul (d₁ 0) (u9Mat 0 1)) (d₂ 1))) =
          φ (giConj (giMul (q₁ * q₂, 0) (giConj (u9Mat 0 1)))) := by rw [h01]
      have h10c : φ (giConj (giMul (giMul (d₁ 1) (u9Mat 1 0)) (d₂ 0))) =
          φ (giConj (giMul (q₁ * q₂, 0) (giConj (u9Mat 1 0)))) := by rw [h10]
      simp only [hφm] at h00 h11
      simp only [hφc, hφm] at h01c h10c
      rw [hQc] at h01c h10c
      have na : φ (d₁ 0) * φ (giConj (d₁ 0)) = φ (q₁ * q₁, 0) := by rw [← hφm, hn1 0]
      have nb : φ (d₁ 1) * φ (giConj (d₁ 1)) = φ (q₁ * q₁, 0) := by rw [← hφm, hn1 1]
      have nc : φ (d₂ 0) * φ (giConj (d₂ 0)) = φ (q₂ * q₂, 0) := by rw [← hφm, hn2 0]
      have ne : φ (d₂ 1) * φ (giConj (d₂ 1)) = φ (q₂ * q₂, 0) := by rw [← hφm, hn2 1]
      have hQN : φ (q₁ * q₂, 0) * φ (q₁ * q₂, 0) = φ (q₁ * q₁, 0) * φ (q₂ * q₂, 0) := by
        rw [← hφm, ← hφm]
        exact congrArg φ (Prod.ext
          (by show q₁ * q₂ * (q₁ * q₂) - 0 * 0 = q₁ * q₁ * (q₂ * q₂) - 0 * 0; ring)
          (by show q₁ * q₂ * 0 + 0 * (q₁ * q₂) = q₁ * q₁ * 0 + 0 * (q₂ * q₂); ring))
      have alg : ∀ (a ac b bc c cc e ec Q N1 N2 U00 U11 V00 V11 W01 W10 X01 X10 : ℤ√(-1)),
          a * U00 * c = Q * V00 → b * U11 * e = Q * V11 → ac * W01 * ec = Q * X01 →
          bc * W10 * cc = Q * X10 → a * ac = N1 → b * bc = N1 → c * cc = N2 → e * ec = N2 →
          Q * Q = N1 * N2 →
          Q * Q * (Q * Q) * (U00 * U11 * (W01 * W10) - V00 * V11 * (X01 * X10)) = 0 := by
        intro a ac b bc c cc e ec Q N1 N2 U00 U11 V00 V11 W01 W10 X01 X10 g1 g2 g3 g4 g5 g6 g7
          g8 g9
        have hP : (a * c * b * e) * (U00 * U11) = Q * Q * (V00 * V11) := by
          linear_combination (b * U11 * e) * g1 + (Q * V00) * g2
        have hP' : (ac * ec * bc * cc) * (W01 * W10) = Q * Q * (X01 * X10) := by
          linear_combination (bc * W10 * cc) * g3 + (Q * X01) * g4
        have hN : (a * c * b * e) * (ac * ec * bc * cc) = N1 * N1 * (N2 * N2) := by
          linear_combination (c * cc * b * bc * e * ec) * g5 + (N1 * b * bc * e * ec) * g7 +
            (N1 * N2 * e * ec) * g6 + (N1 * N2 * N1) * g8
        linear_combination (ac * ec * bc * cc * (W01 * W10)) * hP + (Q * Q * (V00 * V11)) * hP' -
          (U00 * U11 * (W01 * W10)) * hN + (U00 * U11 * (W01 * W10) * (Q * Q + N1 * N2)) * g9
      have fin := alg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h00 h11 h01c h10c na nb nc ne hQN
      have hQ0 : φ (q₁ * q₂, 0) ≠ 0 := fun h => mul_ne_zero hq1 hq2 (congrArg Zsqrtd.re h)
      rcases mul_eq_zero.mp fin with h | h
      · exact mul_ne_zero (mul_ne_zero hQ0 hQ0) (mul_ne_zero hQ0 hQ0) h
      · revert h
        simp only [φ]
        decide
  -- Part 4
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro R _ radd rmul rneg rzero rone _ wt _ tid h_aa h_ac h_za h_na h_mc h_om h_ld hdom
        hchi_tid hchi0 hsep _
      have add_zero' : ∀ x, radd x rzero = x := fun x => by rw [h_ac]; exact h_za x
      have mul_one' : ∀ x, rmul x rone = x := fun x => by rw [h_mc]; exact h_om x
      have hm0 : ∀ x, rmul x rzero = rzero := fun x => by
        have h1 : radd (rmul x rzero) (rmul x rzero) = rmul x rzero := by rw [← h_ld, h_za]
        calc rmul x rzero = radd (radd (rneg (rmul x rzero)) (rmul x rzero)) (rmul x rzero) := by
              rw [h_na, h_za]
          _ = rzero := by rw [h_aa, h1, h_na]
      have key : ∀ χ x : R, χ ≠ rone → rmul χ x = x → x = rzero := by
        intro χ x hχ hx
        have hneg : radd (rmul x (rneg rone)) x = rzero := by
          calc radd (rmul x (rneg rone)) x = radd (rmul x (rneg rone)) (rmul x rone) := by
                rw [mul_one']
            _ = rzero := by rw [← h_ld, h_na, hm0]
        have hprod : rmul x (radd χ (rneg rone)) = rzero := by
          rw [h_ld, h_mc x χ, hx, h_ac]
          exact hneg
        rcases hdom _ _ hprod with h | h
        · exact h
        · exfalso
          apply hχ
          calc χ = radd χ rzero := (add_zero' χ).symm
            _ = radd χ (radd (rneg rone) rone) := by rw [h_na]
            _ = rone := by rw [← h_aa, h, h_za]
      constructor
      · intro hinv a b hne
        rcases hne with hwa | hwb
        · obtain ⟨t, ht⟩ := hsep _ hwa
          have e := hinv t tid a b
          rw [hchi_tid, mul_one'] at e
          exact key _ _ ht e
        · obtain ⟨t, ht⟩ := hsep _ hwb
          have e := hinv tid t a b
          rw [hchi_tid, h_om] at e
          exact key _ _ ht e
      · intro hc t₁ t₂ a b
        by_cases ha : wt a = 0
        · by_cases hb : wt b = 0
          · rw [ha, hb, hchi0, hchi0, h_om, h_om]
          · rw [hc a b (Or.inr hb), hm0]
        · rw [hc a b (Or.inl ha), hm0]
    · intro n
      unfold su2ZeroWeightMult
      constructor
      · rintro ⟨j, -, hj⟩
        rw [if_pos (show n % 2 = 0 by omega)]
      · intro h
        by_cases h2 : n % 2 = 0
        · exact ⟨n / 2, by omega, by omega⟩
        · rw [if_neg h2] at h
          exact absurd h (by decide)
    · intro N hN lam k
      have hfs : ∀ (n : ℕ) (f : Fin n → ℕ), finSumR (· + ·) 0 n f = ∑ i : Fin n, f i := by
        intro n
        induction n with
        | zero => intro f; exact (Fin.sum_univ_zero f).symm
        | succ n ih =>
          intro f
          rw [Fin.sum_univ_castSucc, ← ih]
          rfl
      let g : ℕ → ℤ := fun j => if h : j < N then (lam ⟨j, h⟩ : ℤ) - k else 0
      have hsumg : ∑ i : Fin N, ((lam i : ℤ) - k) = ∑ j ∈ Finset.range N, g j := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        exact (dif_pos (t := fun h => (lam ⟨i, h⟩ : ℤ) - k) (e := fun _ => (0 : ℤ))
          i.isLt).symm
      have hlin : ∑ i : Fin N, ((lam i : ℤ) - k) = ∑ i : Fin N, (lam i : ℤ) - N * k := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
      constructor
      · intro hs
        have hs' : ∑ i : Fin N, (lam i : ℤ) = N * k := by
          have := congrArg (Nat.cast : ℕ → ℤ) hs
          rw [hfs] at this
          push_cast at this
          exact this
        have h0 : ∑ j ∈ Finset.range N, g j = 0 := by
          rw [← hsumg, hlin, hs', sub_self]
        refine ⟨fun i => ∑ j ∈ Finset.range (i.val + 1), g j, ?_, fun i => ?_⟩
        · show ∑ j ∈ Finset.range (N - 1 + 1), g j = 0
          rw [Nat.sub_add_cancel hN]
          exact h0
        · have hg : g i.val = (lam i : ℤ) - k := dif_pos i.isLt
          by_cases hi : 0 < i.val
          · rw [dif_pos hi]
            show (lam i : ℤ) - k = ∑ j ∈ Finset.range (i.val + 1), g j -
              ∑ j ∈ Finset.range (i.val - 1 + 1), g j
            rw [Nat.sub_add_cancel hi, Finset.sum_range_succ, hg]
            ring
          · rw [dif_neg hi]
            have hi0 : i.val = 0 := by omega
            show (lam i : ℤ) - k = ∑ j ∈ Finset.range (i.val + 1), g j - 0
            rw [hi0, Finset.sum_range_one, sub_zero]
            rw [hi0] at hg
            exact hg.symm
      · rintro ⟨c, hc0, hrel⟩
        have key : ∀ m (hm : m < N), ∑ j ∈ Finset.range (m + 1), g j = c ⟨m, hm⟩ := by
          intro m
          induction m with
          | zero =>
            intro hm
            have h := hrel ⟨0, hm⟩
            rw [dif_neg (show ¬ (0 < (⟨0, hm⟩ : Fin N).val) from lt_irrefl 0), sub_zero] at h
            rw [Finset.sum_range_one, ← h]
            exact dif_pos hm
          | succ m ih =>
            intro hm
            have h : (lam ⟨m + 1, hm⟩ : ℤ) - k = c ⟨m + 1, hm⟩ - c ⟨m, by omega⟩ := by
              have h0 := hrel ⟨m + 1, hm⟩
              rw [dif_pos (show 0 < (⟨m + 1, hm⟩ : Fin N).val from Nat.succ_pos m)] at h0
              exact h0
            have hg : g (m + 1) = (lam ⟨m + 1, hm⟩ : ℤ) - k := dif_pos hm
            rw [Finset.sum_range_succ, ih (by omega), hg, h]
            ring
        have hk := key (N - 1) (by omega)
        rw [hc0, Nat.sub_add_cancel hN, ← hsumg, hlin, sub_eq_zero] at hk
        rw [hfs]
        exact_mod_cast hk
    · intro a b c
      unfold IsSSYT21
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
