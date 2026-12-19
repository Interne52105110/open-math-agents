import OMAStatements.S_mo_386403
import Mathlib

/-!
The octagon with vertices `(±2, ±1)` and `(±1, ±2)` is an orbit of the dihedral group of the
square (the signed permutation matrices), which acts irreducibly on the plane: an invariant
line would be fixed by the reflection `(x, y) ↦ (x, -y)`, hence be an axis, and the swap
`(x, y) ↦ (y, x)` exchanges the two axes. All vertices lie on the circle `x² + y² = 5`; points
of that circle are extreme in the closed disk, which gives that every vertex is extreme and
that no three vertices are collinear. The edges alternate between squared lengths `2` and `4`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_386403.main := by
  obtain ⟨V, hVdef⟩ : ∃ V : Set (ℝ × ℝ), ∀ z, z ∈ V ↔
      ((|z.1| = 2 ∧ |z.2| = 1) ∨ (|z.1| = 1 ∧ |z.2| = 2)) :=
    ⟨{z | (|z.1| = 2 ∧ |z.2| = 1) ∨ (|z.1| = 1 ∧ |z.2| = 2)}, fun z => Iff.rfl⟩
  have hV : ∀ z : ℝ × ℝ, z ∈ V ↔ (z = (2, 1) ∨ z = (2, -1) ∨ z = (-2, 1) ∨ z = (-2, -1) ∨
      z = (1, 2) ∨ z = (1, -2) ∨ z = (-1, 2) ∨ z = (-1, -2)) := by
    rintro ⟨a, b⟩
    rw [hVdef]
    show (|a| = 2 ∧ |b| = 1 ∨ |a| = 1 ∧ |b| = 2) ↔ _
    constructor
    · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
      · rcases (abs_eq (by norm_num)).1 ha with rfl | rfl <;>
          rcases (abs_eq (by norm_num)).1 hb with rfl | rfl <;> norm_num
      · rcases (abs_eq (by norm_num)).1 ha with rfl | rfl <;>
          rcases (abs_eq (by norm_num)).1 hb with rfl | rfl <;> norm_num
    · rintro (h | h | h | h | h | h | h | h) <;> rw [Prod.mk.injEq] at h <;>
        rcases h with ⟨rfl, rfl⟩ <;> norm_num
  have hA : ((2 : ℝ), (1 : ℝ)) ∈ V := (hV _).2 (Or.inl rfl)
  have hB : ((2 : ℝ), (-1 : ℝ)) ∈ V := (hV _).2 (Or.inr (Or.inl rfl))
  have hC : ((1 : ℝ), (2 : ℝ)) ∈ V := (hV _).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hE : ((-1 : ℝ), (2 : ℝ)) ∈ V :=
    (hV _).2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  have hfin : V.Finite :=
    (Set.toFinite ({(2, 1), (2, -1), (-2, 1), (-2, -1), (1, 2), (1, -2), (-1, 2), (-1, -2)} :
      Set (ℝ × ℝ))).subset (fun z hz => (hV z).1 hz)
  have hnorm : ∀ z ∈ V, z.1 ^ 2 + z.2 ^ 2 = 5 := by
    intro z hz
    rw [← sq_abs z.1, ← sq_abs z.2]
    rcases (hVdef z).1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> norm_num [h1, h2]
  obtain ⟨D, hD⟩ : ∃ D : Set (ℝ × ℝ), ∀ z, z ∈ D ↔ z.1 ^ 2 + z.2 ^ 2 ≤ 5 :=
    ⟨{z | z.1 ^ 2 + z.2 ^ 2 ≤ 5}, fun z => Iff.rfl⟩
  have hid : ∀ a b u1 u2 v1 v2 : ℝ, a + b = 1 →
      (a * u1 + b * v1) ^ 2 + (a * u2 + b * v2) ^ 2 =
        a * (u1 ^ 2 + u2 ^ 2) + b * (v1 ^ 2 + v2 ^ 2) - a * b * ((u1 - v1) ^ 2 + (u2 - v2) ^ 2) := by
    intro a b u1 u2 v1 v2 hab
    obtain rfl : b = 1 - a := by linarith
    ring
  have hDconv : Convex ℝ D := by
    intro y1 hy1 y2 hy2 a b ha hb hab
    rw [hD] at hy1 hy2 ⊢
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [hid a b _ _ _ _ hab]
    nlinarith [mul_nonneg (mul_nonneg ha hb)
      (add_nonneg (sq_nonneg (y1.1 - y2.1)) (sq_nonneg (y1.2 - y2.2))),
      mul_le_mul_of_nonneg_left hy1 ha, mul_le_mul_of_nonneg_left hy2 hb]
  have hext : ∀ x : ℝ × ℝ, x.1 ^ 2 + x.2 ^ 2 = 5 → x ∈ D.extremePoints ℝ := by
    intro x hx
    rw [mem_extremePoints_iff_left]
    refine ⟨(hD x).2 hx.le, ?_⟩
    rintro y1 hy1 y2 hy2 ⟨a, b, ha, hb, hab, rfl⟩
    rw [hD] at hy1 hy2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hx
    rw [hid a b _ _ _ _ hab] at hx
    have hS : (y1.1 - y2.1) ^ 2 + (y1.2 - y2.2) ^ 2 ≤ 0 := by
      by_contra hc
      rw [not_le] at hc
      nlinarith [mul_pos (mul_pos ha hb) hc, mul_le_mul_of_nonneg_left hy1 ha.le,
        mul_le_mul_of_nonneg_left hy2 hb.le]
    have e1 : y1.1 = y2.1 := by nlinarith [sq_nonneg (y1.1 - y2.1), sq_nonneg (y1.2 - y2.2)]
    have e2 : y1.2 = y2.2 := by nlinarith [sq_nonneg (y1.1 - y2.1), sq_nonneg (y1.2 - y2.2)]
    have hy : y1 = y2 := Prod.ext e1 e2
    subst hy
    rw [← add_smul, hab, one_smul]
  have hCD : convexHull ℝ V ⊆ D := convexHull_min (fun z hz => (hD z).2 (hnorm z hz).le) hDconv
  have hextV : (convexHull ℝ V).extremePoints ℝ = V :=
    Set.Subset.antisymm extremePoints_convexHull_subset (fun x hx =>
      inter_extremePoints_subset_extremePoints_of_subset hCD
        ⟨subset_convexHull ℝ V hx, hext x (hnorm x hx)⟩)
  have hspan : affineSpan ℝ V = ⊤ := by
    rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nontrivial, eq_top_iff]
    intro v _
    have h1 := vsub_mem_vectorSpan ℝ hA hB
    have h2 := vsub_mem_vectorSpan ℝ hC hE
    have e : v = (v.2 / 2) • (((2 : ℝ), (1 : ℝ)) -ᵥ ((2 : ℝ), (-1 : ℝ))) +
        (v.1 / 2) • (((1 : ℝ), (2 : ℝ)) -ᵥ ((-1 : ℝ), (2 : ℝ))) := by
      rw [vsub_eq_sub, vsub_eq_sub]
      ext
      · show v.1 = v.2 / 2 * (2 - 2) + v.1 / 2 * (1 - -1)
        ring
      · show v.2 = v.2 / 2 * (1 - -1) + v.1 / 2 * (2 - 2)
        ring
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2)
  have hcol : ∀ p ∈ V, ∀ q ∈ V, ∀ r ∈ V, p ≠ q → q ≠ r → p ≠ r →
      ¬ Collinear ℝ ({p, q, r} : Set (ℝ × ℝ)) := by
    intro p hp q hq r hr hpq hqr hpr hc
    have hmid : ∀ x ∈ V, ∀ y ∈ V, ∀ z ∈ V, x ≠ y → z ≠ y → Wbtw ℝ x y z → False := by
      intro x hx y hy z hz hxy hzy hw
      exact hxy ((mem_extremePoints_iff_left.1 (hext y (hnorm y hy))).2 x
        ((hD x).2 (hnorm x hx).le) z ((hD z).2 (hnorm z hz).le)
        (mem_openSegment_of_ne_left_right hxy hzy hw.mem_segment))
    rcases hc.wbtw_or_wbtw_or_wbtw with h | h | h
    · exact hmid p hp q hq r hr hpq (Ne.symm hqr) h
    · exact hmid q hq r hr p hp hqr hpr h
    · exact hmid r hr p hp q hq (Ne.symm hpr) (Ne.symm hpq) h
  -- the generating symmetries
  obtain ⟨F, hF⟩ : ∃ F : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ), ∀ z, F z = (z.1, -z.2) :=
    ⟨{ toFun := fun z => (z.1, -z.2)
       invFun := fun z => (z.1, -z.2)
       map_add' := fun a b => Prod.ext rfl (neg_add a.2 b.2)
       map_smul' := fun c a => Prod.ext rfl (show -(c * a.2) = c * -a.2 by ring)
       left_inv := fun a => Prod.ext rfl (neg_neg a.2)
       right_inv := fun a => Prod.ext rfl (neg_neg a.2) }, fun z => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ), ∀ z, G z = (-z.1, z.2) :=
    ⟨{ toFun := fun z => (-z.1, z.2)
       invFun := fun z => (-z.1, z.2)
       map_add' := fun a b => Prod.ext (neg_add a.1 b.1) rfl
       map_smul' := fun c a => Prod.ext (show -(c * a.1) = c * -a.1 by ring) rfl
       left_inv := fun a => Prod.ext (neg_neg a.1) rfl
       right_inv := fun a => Prod.ext (neg_neg a.1) rfl }, fun z => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ), ∀ z, S z = (z.2, z.1) :=
    ⟨{ toFun := fun z => (z.2, z.1)
       invFun := fun z => (z.2, z.1)
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl
       left_inv := fun _ => rfl
       right_inv := fun _ => rfl }, fun z => rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ((ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ)) → Prop, ∀ g, P g ↔
      ((∀ p q, OMA.S_mo_386403.sqDist (g p) (g q) = OMA.S_mo_386403.sqDist p q) ∧
        ∀ z, g z ∈ V ↔ z ∈ V) :=
    ⟨fun g => (∀ p q, OMA.S_mo_386403.sqDist (g p) (g q) = OMA.S_mo_386403.sqDist p q) ∧
        ∀ z, g z ∈ V ↔ z ∈ V, fun _ => Iff.rfl⟩
  have hPF : P F := (hP F).2 ⟨fun p q => by simp only [hF, OMA.S_mo_386403.sqDist]; ring,
    fun z => by
      rw [hF, hVdef, hVdef]
      show (|z.1| = 2 ∧ |-z.2| = 1 ∨ |z.1| = 1 ∧ |-z.2| = 2) ↔ _
      rw [abs_neg]⟩
  have hPG : P G := (hP G).2 ⟨fun p q => by simp only [hG, OMA.S_mo_386403.sqDist]; ring,
    fun z => by
      rw [hG, hVdef, hVdef]
      show (|-z.1| = 2 ∧ |z.2| = 1 ∨ |-z.1| = 1 ∧ |z.2| = 2) ↔ _
      rw [abs_neg]⟩
  have hPS : P S := (hP S).2 ⟨fun p q => by simp only [hS, OMA.S_mo_386403.sqDist]; ring,
    fun z => by
      rw [hS, hVdef, hVdef]
      exact ⟨fun h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩),
        fun h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩)⟩⟩
  have hPtrans : ∀ g h, P g → P h → P (g.trans h) := by
    intro g h hg hh
    rw [hP] at hg hh ⊢
    exact ⟨fun p q => by
        rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hh.1, hg.1],
      fun z => by rw [LinearEquiv.trans_apply, hh.2, hg.2]⟩
  have hPsymm : ∀ g, P g → P g.symm := by
    intro g hg
    rw [hP] at hg ⊢
    exact ⟨fun p q => by
        rw [← hg.1 (g.symm p) (g.symm q), LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply],
      fun z => by rw [← hg.2 (g.symm z), LinearEquiv.apply_symm_apply]⟩
  have hPsym : ∀ g, P g → OMA.S_mo_386403.Symmetry V g := by
    intro g hg
    rw [hP] at hg
    unfold OMA.S_mo_386403.Symmetry
    refine ⟨hg.1, ?_⟩
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hg.2 w).2 hw
    · intro hz
      exact ⟨g.symm z, (hg.2 _).1 (by rwa [LinearEquiv.apply_symm_apply]),
        LinearEquiv.apply_symm_apply g z⟩
  have hreach : ∀ p ∈ V, ∃ g, P g ∧ g (2, 1) = p := by
    intro p hp
    rcases (hV p).1 hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨LinearEquiv.refl ℝ (ℝ × ℝ), (hP _).2 ⟨fun _ _ => rfl, fun _ => Iff.rfl⟩, rfl⟩
    · exact ⟨F, hPF, by rw [hF]⟩
    · exact ⟨G, hPG, by rw [hG]⟩
    · exact ⟨F.trans G, hPtrans _ _ hPF hPG, by rw [LinearEquiv.trans_apply, hF, hG]⟩
    · exact ⟨S, hPS, by rw [hS]⟩
    · exact ⟨S.trans F, hPtrans _ _ hPS hPF, by rw [LinearEquiv.trans_apply, hS, hF]⟩
    · exact ⟨S.trans G, hPtrans _ _ hPS hPG, by rw [LinearEquiv.trans_apply, hS, hG]⟩
    · exact ⟨(S.trans F).trans G, hPtrans _ _ (hPtrans _ _ hPS hPF) hPG, by
        rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hS, hF, hG]⟩
  have htrans : ∀ p ∈ V, ∀ q ∈ V, ∃ g : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ),
      OMA.S_mo_386403.Symmetry V g ∧ g p = q := by
    intro p hp q hq
    obtain ⟨g1, hg1, e1⟩ := hreach p hp
    obtain ⟨g2, hg2, e2⟩ := hreach q hq
    refine ⟨g1.symm.trans g2, hPsym _ (hPtrans _ _ (hPsymm _ hg1) hg2), ?_⟩
    rw [LinearEquiv.trans_apply, ← e1, LinearEquiv.symm_apply_apply, e2]
  have hirr : ∀ W : Submodule ℝ (ℝ × ℝ),
      (∀ g : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ), OMA.S_mo_386403.Symmetry V g → ∀ x ∈ W, g x ∈ W) →
        W = ⊥ ∨ W = ⊤ := by
    intro W hW
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    right
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hSym := hW S (hPsym S hPS)
    have hFw : F w ∈ W := hW F (hPsym F hPF) w hwW
    rw [hF] at hFw
    have ha : (w.1, (0 : ℝ)) ∈ W := by
      have h := W.smul_mem (1 / 2 : ℝ) (W.add_mem hwW hFw)
      have e : (w.1, (0 : ℝ)) = (1 / 2 : ℝ) • (w + (w.1, -w.2)) := by
        ext
        · show w.1 = 1 / 2 * (w.1 + w.1)
          ring
        · show (0 : ℝ) = 1 / 2 * (w.2 + -w.2)
          ring
      rw [e]
      exact h
    have hb : ((0 : ℝ), w.2) ∈ W := by
      have h := W.smul_mem (1 / 2 : ℝ) (W.sub_mem hwW hFw)
      have e : ((0 : ℝ), w.2) = (1 / 2 : ℝ) • (w - (w.1, -w.2)) := by
        ext
        · show (0 : ℝ) = 1 / 2 * (w.1 - w.1)
          ring
        · show w.2 = 1 / 2 * (w.2 - -w.2)
          ring
      rw [e]
      exact h
    have hbasis : ((1 : ℝ), (0 : ℝ)) ∈ W ∧ ((0 : ℝ), (1 : ℝ)) ∈ W := by
      by_cases h1 : w.1 = 0
      · have h2 : w.2 ≠ 0 := fun h2 => hw0 (Prod.ext h1 h2)
        have h01 : ((0 : ℝ), (1 : ℝ)) ∈ W := by
          have h := W.smul_mem (w.2)⁻¹ hb
          have e : ((0 : ℝ), (1 : ℝ)) = (w.2)⁻¹ • ((0 : ℝ), w.2) := by
            ext
            · exact (mul_zero _).symm
            · exact (inv_mul_cancel₀ h2).symm
          rw [e]
          exact h
        refine ⟨?_, h01⟩
        have := hSym _ h01
        rw [hS] at this
        exact this
      · have h10 : ((1 : ℝ), (0 : ℝ)) ∈ W := by
          have h := W.smul_mem (w.1)⁻¹ ha
          have e : ((1 : ℝ), (0 : ℝ)) = (w.1)⁻¹ • (w.1, (0 : ℝ)) := by
            ext
            · exact (inv_mul_cancel₀ h1).symm
            · exact (mul_zero _).symm
          rw [e]
          exact h
        refine ⟨h10, ?_⟩
        have := hSym _ h10
        rw [hS] at this
        exact this
    obtain ⟨h10, h01⟩ := hbasis
    rw [eq_top_iff]
    intro v _
    have e : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext
      · show v.1 = v.1 * 1 + v.2 * 0
        ring
      · show v.2 = v.1 * 0 + v.2 * 1
        ring
    rw [e]
    exact W.add_mem (W.smul_mem _ h10) (W.smul_mem _ h01)
  obtain ⟨f1, hf1⟩ : ∃ f : (ℝ × ℝ) →ₗ[ℝ] ℝ, ∀ z, f z = z.1 + z.2 :=
    ⟨LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ, fun _ => rfl⟩
  obtain ⟨f2, hf2⟩ : ∃ f : (ℝ × ℝ) →ₗ[ℝ] ℝ, ∀ z, f z = z.1 :=
    ⟨LinearMap.fst ℝ ℝ ℝ, fun _ => rfl⟩
  have hE1 : OMA.S_mo_386403.Edge V (2, 1) (1, 2) := by
    unfold OMA.S_mo_386403.Edge
    refine ⟨hA, hC, by norm_num, f1, 3, ?_, ?_, ?_⟩
    · intro h
      have := hf1 (1, 0)
      rw [h, LinearMap.zero_apply] at this
      norm_num at this
    · intro z hz
      rcases (hV z).1 hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [hf1]
    · ext z
      show z ∈ V ∧ f1 z = 3 ↔ z = (2, 1) ∨ z = (1, 2)
      constructor
      · rintro ⟨hz, hfz⟩
        rw [hf1] at hfz
        rcases (hV z).1 hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          revert hfz <;> norm_num
      · rintro (rfl | rfl)
        · exact ⟨hA, by rw [hf1]; norm_num⟩
        · exact ⟨hC, by rw [hf1]; norm_num⟩
  have hE2 : OMA.S_mo_386403.Edge V (2, 1) (2, -1) := by
    unfold OMA.S_mo_386403.Edge
    refine ⟨hA, hB, by norm_num, f2, 2, ?_, ?_, ?_⟩
    · intro h
      have := hf2 (1, 0)
      rw [h, LinearMap.zero_apply] at this
      norm_num at this
    · intro z hz
      rcases (hV z).1 hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [hf2]
    · ext z
      show z ∈ V ∧ f2 z = 2 ↔ z = (2, 1) ∨ z = (2, -1)
      constructor
      · rintro ⟨hz, hfz⟩
        rw [hf2] at hfz
        rcases (hV z).1 hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          revert hfz <;> norm_num
      · rintro (rfl | rfl)
        · exact ⟨hA, by rw [hf2]⟩
        · exact ⟨hB, by rw [hf2]⟩
  refine ⟨V, hfin, hextV, hspan, hcol, htrans, hirr, (2, 1), (1, 2), (2, 1), (2, -1), hE1, hE2, ?_⟩
  norm_num [OMA.S_mo_386403.sqDist]
