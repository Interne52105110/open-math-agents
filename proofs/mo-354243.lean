import OMAStatements.S_mo_354243
import Mathlib

/-!
Parts 1-3 are explicit computations: the ring axioms are polynomial identities checked
componentwise by `ring`, and every numerical claim is evaluated by `decide`.
For Part 4 a homogeneous polynomial `p` of degree `d` is read as the coefficient sequence
`E d p : ℕ → ℤ` (zero beyond `d`). Multiplication by `x₀` keeps this sequence and
multiplication by `x₁` shifts it, so the syzygy equation becomes the family of scalar
equations `p2 i + p3 (i - 2) + p4 (i - 3) = 0`, from which the generators `u, v` of the
syzygy module are read off explicitly.
-/

open OMA.S_mo_354243 in
theorem OMA.solution : type_of% @OMA.S_mo_354243.main := by
  have hg : ∀ a b : Gr25Chow, a.s00 = b.s00 → a.s10 = b.s10 → a.s20 = b.s20 →
      a.s11 = b.s11 → a.s30 = b.s30 → a.s21 = b.s21 → a.s31 = b.s31 → a.s22 = b.s22 →
      a.s32 = b.s32 → a.s33 = b.s33 → a = b := by
    rintro ⟨⟩ ⟨⟩ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact (Gr25Chow.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  have hi : ∀ a b : IncidenceChow, a.c0 = b.c0 → a.h1 = b.h1 → a.x1 = b.x1 →
      a.hx1 = b.hx1 → a.x2 = b.x2 → a.hx2 = b.hx2 → a.x3 = b.x3 → a.hx3 = b.hx3 → a = b := by
    rintro ⟨⟩ ⟨⟩ h0 h1 h2 h3 h4 h5 h6 h7
    exact (IncidenceChow.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mpr
      ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩
  have hl : ∀ a b : LineChow, a.c0 = b.c0 → a.h1 = b.h1 → a = b := by
    rintro ⟨⟩ ⟨⟩ h0 h1
    exact (LineChow.mk.injEq _ _ _ _).mpr ⟨h0, h1⟩
  have hs : scrollDegreeGr25 = 320 := by decide
  have hf : fultonIncidentCount = 81 := by decide
  have h13 : ∀ d : K3HyperplaneData, d.scrollClassCoeff = 80 ∧ d.lineSelfInt = -2 ∧
      d.residualDotL = 82 ∧ d.incidentCount = 81 ∧ d.incidentCount = fultonIncidentCount := by
    intro d
    have h1 := d.scrollClass_eq
    have h2 := d.adjunction_eq
    have h3 := d.scrollRestrict_eq
    have h4 := d.incidentCount_eq
    rw [hs] at h1
    rw [hf]
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  have cube : ∀ z : ℤ, z * z * z = 0 → z = 0 := fun z h =>
    (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp (by linear_combination h)
  -- coefficient sequences of homogeneous polynomials
  let E : (d : ℕ) → HomogPoly d → ℕ → ℤ := fun d p i => if h : i < d + 1 then p ⟨i, h⟩ else 0
  have Eval : ∀ (d : ℕ) (p : HomogPoly d) (j : ℕ) (hj : j < d + 1), E d p j = p ⟨j, hj⟩ :=
    fun d p j hj => dif_pos hj
  have Ebig : ∀ (d : ℕ) (p : HomogPoly d) (j : ℕ), d + 1 ≤ j → E d p j = 0 :=
    fun d p j hj => dif_neg (by omega)
  have Eext : ∀ (d : ℕ) (p q : HomogPoly d), (∀ j, E d p j = E d q j) → p = q := by
    intro d p q h
    funext k
    have hk := h k.val
    rw [Eval d p k.val k.isLt, Eval d q k.val k.isLt] at hk
    exact hk
  have E0 : ∀ (d : ℕ) (p : HomogPoly d) (i : ℕ),
      E (d + 1) (HomogPoly.mulX0 p) i = E d p i := by
    intro d p i
    by_cases h1 : i < d + 1
    · exact (Eval (d + 1) (HomogPoly.mulX0 p) i (by omega)).trans rfl
    · rw [Ebig d p i (by omega)]
      by_cases h2 : i < d + 1 + 1
      · exact (Eval (d + 1) (HomogPoly.mulX0 p) i h2).trans (Ebig d p i (by omega))
      · exact Ebig (d + 1) _ i (by omega)
  have E1 : ∀ (d : ℕ) (p : HomogPoly d) (i : ℕ),
      E (d + 1) (HomogPoly.mulX1 p) i = if 0 < i then E d p (i - 1) else 0 := by
    intro d p i
    by_cases h1 : i < d + 1 + 1
    · refine (Eval (d + 1) (HomogPoly.mulX1 p) i h1).trans ?_
      show (if h : 0 < i then p ⟨i - 1, by omega⟩ else 0) = _
      by_cases h0 : 0 < i
      · rw [dif_pos h0, if_pos h0, Eval d p (i - 1) (by omega)]
      · rw [dif_neg h0, if_neg h0]
    · rw [Ebig (d + 1) _ i (by omega)]
      by_cases h0 : 0 < i
      · rw [if_pos h0, Ebig d p (i - 1) (by omega)]
      · rw [if_neg h0]
  have Eadd : ∀ (d : ℕ) (p q : HomogPoly d) (i : ℕ),
      E d (HomogPoly.add p q) i = E d p i + E d q i := by
    intro d p q i
    by_cases h : i < d + 1
    · rw [Eval d p i h, Eval d q i h]
      exact Eval d (HomogPoly.add p q) i h
    · rw [Ebig d p i (by omega), Ebig d q i (by omega), add_zero]
      exact Ebig d _ i (by omega)
  have Esub : ∀ (d : ℕ) (p q : HomogPoly d) (i : ℕ),
      E d (HomogPoly.sub p q) i = E d p i - E d q i := by
    intro d p q i
    by_cases h : i < d + 1
    · rw [Eval d p i h, Eval d q i h]
      exact Eval d (HomogPoly.sub p q) i h
    · rw [Ebig d p i (by omega), Ebig d q i (by omega), sub_zero]
      exact Ebig d _ i (by omega)
  have Eneg : ∀ (d : ℕ) (p : HomogPoly d) (i : ℕ), E d (HomogPoly.neg p) i = -E d p i := by
    intro d p i
    by_cases h : i < d + 1
    · rw [Eval d p i h]
      exact Eval d (HomogPoly.neg p) i h
    · rw [Ebig d p i (by omega), neg_zero]
      exact Ebig d _ i (by omega)
  have Ezero : ∀ (d : ℕ) (i : ℕ), E d (HomogPoly.zero d) i = 0 := by
    intro d i
    by_cases h : i < d + 1
    · exact Eval d (HomogPoly.zero d) i h
    · exact Ebig d _ i (by omega)
  have hcub : ∀ (d : ℕ) (p2 p3 p4 : HomogPoly d) (i : ℕ),
      E (d + 3) (cubicPartialMap p2 p3 p4) i = E d p2 i +
        (if 0 < i then (if 0 < i - 1 then E d p3 (i - 1 - 1) else 0) else 0) +
        (if 0 < i then (if 0 < i - 1 then (if 0 < i - 1 - 1 then E d p4 (i - 1 - 1 - 1)
          else 0) else 0) else 0) := by
    intro d p2 p3 p4 i
    simp only [cubicPartialMap, Eadd, E0, E1]
  have key : ∀ (d : ℕ) (p2 p3 p4 : HomogPoly d),
      cubicPartialMap p2 p3 p4 = HomogPoly.zero (d + 3) ↔ ∀ i, E d p2 i +
        (if 0 < i then (if 0 < i - 1 then E d p3 (i - 1 - 1) else 0) else 0) +
        (if 0 < i then (if 0 < i - 1 then (if 0 < i - 1 - 1 then E d p4 (i - 1 - 1 - 1)
          else 0) else 0) else 0) = 0 := by
    intro d p2 p3 p4
    constructor
    · intro h i
      have t := hcub d p2 p3 p4 i
      rw [h, Ezero] at t
      exact t.symm
    · intro h
      apply Eext
      intro i
      rw [hcub, Ezero]
      exact h i
  refine ⟨?_, ?_, ?_, ?_, hs, ?_, ?_, ?_, ?_, ?_, ?_, hf, h13, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y z
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply hg <;> simp only [Gr25Chow.add] <;> ring
    · apply hg <;> simp only [Gr25Chow.add] <;> ring
    · apply hg <;> simp only [Gr25Chow.add, Gr25Chow.zero] <;> ring
    · apply hg <;> simp only [Gr25Chow.add, Gr25Chow.neg, Gr25Chow.zero] <;> ring
    · apply hg <;>
        simp only [Gr25Chow.mul, Gr25Chow.mulC1, Gr25Chow.mulC2, Gr25Chow.smul, Gr25Chow.sub,
          Gr25Chow.add, Gr25Chow.neg] <;> ring
    · apply hg <;>
        simp only [Gr25Chow.mul, Gr25Chow.mulC1, Gr25Chow.mulC2, Gr25Chow.smul, Gr25Chow.sub,
          Gr25Chow.add, Gr25Chow.neg] <;> ring
    · apply hg <;>
        simp only [Gr25Chow.mul, Gr25Chow.mulC1, Gr25Chow.mulC2, Gr25Chow.smul, Gr25Chow.sub,
          Gr25Chow.add, Gr25Chow.neg, Gr25Chow.one] <;> ring
    · apply hg <;>
        simp only [Gr25Chow.mul, Gr25Chow.mulC1, Gr25Chow.mulC2, Gr25Chow.smul, Gr25Chow.sub,
          Gr25Chow.add, Gr25Chow.neg] <;> ring
  · dsimp only
    refine ⟨?_, ?_⟩ <;> apply hg <;> decide
  · intro a b
    ring
  · apply hg <;> decide
  · intro a b c
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply hi <;> simp only [IncidenceChow.add] <;> ring
    · apply hi <;> simp only [IncidenceChow.add] <;> ring
    · apply hi <;> simp only [IncidenceChow.add, IncidenceChow.zero] <;> ring
    · apply hi <;> simp only [IncidenceChow.add, IncidenceChow.neg, IncidenceChow.zero] <;> ring
    · apply hi <;>
        simp only [IncidenceChow.mul, IncidenceChow.mulH, IncidenceChow.mulXi,
          IncidenceChow.add, IncidenceChow.smul] <;> ring
    · apply hi <;>
        simp only [IncidenceChow.mul, IncidenceChow.mulH, IncidenceChow.mulXi,
          IncidenceChow.add, IncidenceChow.smul] <;> ring
    · apply hi <;>
        simp only [IncidenceChow.mul, IncidenceChow.mulH, IncidenceChow.mulXi,
          IncidenceChow.add, IncidenceChow.smul, IncidenceChow.one] <;> ring
    · apply hi <;>
        simp only [IncidenceChow.mul, IncidenceChow.mulH, IncidenceChow.mulXi,
          IncidenceChow.add, IncidenceChow.smul] <;> ring
  · dsimp only
    refine ⟨?_, ?_⟩ <;> apply hi <;> decide
  · intro a b
    refine ⟨?_, ?_⟩
    · apply hl
      · simp only [pullbackC0, IncidenceChow.add, LineChow.add]
      · simp only [pullbackC0, IncidenceChow.add, LineChow.add]
        ring
    · apply hl <;>
        simp only [pullbackC0, IncidenceChow.mul, IncidenceChow.mulH, IncidenceChow.mulXi,
          IncidenceChow.add, IncidenceChow.smul, LineChow.mul] <;> ring
  · decide
  · decide
  · decide
  · intro d1 d2
    rw [(h13 d1).2.2.2.1, (h13 d2).2.2.2.1]
  · exact ⟨⟨80, -2, 82, 81, by decide, by decide, by decide, by decide⟩, rfl⟩
  · intro x0 x1 h0 _ h1
    exact ⟨cube x0 h0, cube x1 h1⟩
  · intro p2 p3 p4
    refine (key 1 p2 p3 p4).trans ?_
    constructor
    · intro h
      have p4top : E 1 p4 1 = 0 := by
        have t : E 1 p2 4 + E 1 p3 2 + E 1 p4 1 = 0 := by simpa using h 4
        rw [Ebig 1 p2 4 (by omega), Ebig 1 p3 2 (by omega)] at t
        linarith
      obtain ⟨u, hu⟩ : ∃ u : HomogPoly 0, ∀ j, E 0 u j = -E 1 p4 j := by
        refine ⟨fun _ => -E 1 p4 0, fun j => ?_⟩
        by_cases hj : j < 1
        · obtain rfl : j = 0 := by omega
          exact Eval 0 (fun _ => -E 1 p4 0) 0 hj
        · refine (Ebig 0 (fun _ => -E 1 p4 0) j (by omega)).trans ?_
          by_cases hj2 : j = 1
          · rw [hj2, p4top, neg_zero]
          · rw [Ebig 1 p4 j (by omega), neg_zero]
      refine ⟨u, ⟨?_, ?_, ?_⟩, ?_⟩
      · apply Eext
        intro i
        rw [Ezero]
        by_cases hi : i < 2
        · interval_cases i
          · simpa using h 0
          · simpa using h 1
        · exact Ebig 1 p2 i (by omega)
      · apply Eext
        intro i
        rw [E1]
        by_cases hi : i < 2
        · interval_cases i
          · have t : E 1 p2 2 + E 1 p3 0 = 0 := by simpa using h 2
            rw [Ebig 1 p2 2 (by omega)] at t
            simpa using t
          · have t : E 1 p2 3 + E 1 p3 1 + E 1 p4 0 = 0 := by simpa using h 3
            rw [Ebig 1 p2 3 (by omega)] at t
            rw [if_pos (show 0 < 1 by omega), hu, show 1 - 1 = 0 from rfl]
            linarith
        · rw [Ebig 1 p3 i (by omega), if_pos (show 0 < i by omega),
            Ebig 0 u (i - 1) (by omega)]
      · apply Eext
        intro i
        rw [Eneg, E0, hu, neg_neg]
      · rintro u' ⟨-, -, hp4'⟩
        apply Eext
        intro j
        have e : E 1 p4 j = E 1 (HomogPoly.neg (HomogPoly.mulX0 u')) j := by rw [hp4']
        rw [Eneg, E0] at e
        rw [hu, e, neg_neg]
    · rintro ⟨u, ⟨hp2, hp3, hp4⟩, -⟩ i
      subst hp2 hp3 hp4
      simp only [Ezero, E1, E0, Eneg]
      split_ifs <;> omega
  · intro m p2 p3 p4
    refine (key (m + 2) p2 p3 p4).trans ?_
    constructor
    · intro h
      have p4top : E (m + 2) p4 (m + 2) = 0 := by
        have t : E (m + 2) p2 (m + 5) + E (m + 2) p3 (m + 3) + E (m + 2) p4 (m + 2) = 0 := by
          simpa using h (m + 5)
        rw [Ebig (m + 2) p2 (m + 5) (by omega), Ebig (m + 2) p3 (m + 3) (by omega)] at t
        linarith
      obtain ⟨u, hu⟩ : ∃ u : HomogPoly (m + 1), ∀ j, E (m + 1) u j = -E (m + 2) p4 j := by
        refine ⟨fun k => -E (m + 2) p4 k.val, fun j => ?_⟩
        by_cases hj : j < m + 2
        · exact Eval (m + 1) (fun k => -E (m + 2) p4 k.val) j hj
        · refine (Ebig (m + 1) (fun k => -E (m + 2) p4 k.val) j (by omega)).trans ?_
          by_cases hj2 : j = m + 2
          · rw [hj2, p4top, neg_zero]
          · rw [Ebig (m + 2) p4 j (by omega), neg_zero]
      obtain ⟨v, hv⟩ : ∃ v : HomogPoly m, ∀ j, E m v j = E (m + 2) p2 (j + 2) := by
        refine ⟨fun k => E (m + 2) p2 (k.val + 2), fun j => ?_⟩
        by_cases hj : j < m + 1
        · exact Eval m (fun k => E (m + 2) p2 (k.val + 2)) j hj
        · exact (Ebig m (fun k => E (m + 2) p2 (k.val + 2)) j (by omega)).trans
            (Ebig (m + 2) p2 (j + 2) (by omega)).symm
      refine ⟨(u, v), ⟨?_, ?_, ?_⟩, ?_⟩
      · apply Eext
        intro i
        rw [E1, E1, hv]
        by_cases hi0 : 0 < i
        · by_cases hi1 : 0 < i - 1
          · rw [if_pos hi0, if_pos hi1, show i - 1 - 1 + 2 = i by omega]
          · rw [if_pos hi0, if_neg hi1]
            have hi : i = 1 := by omega
            subst hi
            simpa using h 1
        · rw [if_neg hi0]
          have hi : i = 0 := by omega
          subst hi
          simpa using h 0
      · apply Eext
        intro i
        rw [Esub, E1, E0, E0, hv]
        have t := h (i + 2)
        rw [show i + 2 - 1 - 1 = i by omega] at t
        simp only [show 0 < i + 2 by omega, show 0 < i + 2 - 1 by omega, ↓reduceIte] at t
        by_cases hi : 0 < i
        · rw [if_pos hi] at t ⊢
          rw [hu]
          linarith
        · rw [if_neg hi] at t ⊢
          linarith
      · apply Eext
        intro i
        rw [Eneg, E0, hu, neg_neg]
      · rintro ⟨u', v'⟩ ⟨hp2', -, hp4'⟩
        refine Prod.ext ?_ ?_
        · apply Eext
          intro j
          show E (m + 1) u' j = E (m + 1) u j
          have e : E (m + 2) p4 j = E (m + 2) (HomogPoly.neg (HomogPoly.mulX0 u')) j := by
            rw [hp4']
          rw [Eneg, E0] at e
          rw [hu, e, neg_neg]
        · apply Eext
          intro j
          show E m v' j = E m v j
          have e : E (m + 2) p2 (j + 2) =
              E (m + 2) (HomogPoly.mulX1 (HomogPoly.mulX1 v')) (j + 2) := by
            rw [hp2']
          rw [E1, E1, if_pos (show 0 < j + 2 by omega), if_pos (show 0 < j + 2 - 1 by omega),
            show j + 2 - 1 - 1 = j by omega] at e
          rw [hv, e]
    · rintro ⟨⟨u, v⟩, ⟨hp2, hp3, hp4⟩, -⟩ i
      subst hp2 hp3 hp4
      simp only [E1, E0, Esub, Eneg]
      split_ifs <;> omega
