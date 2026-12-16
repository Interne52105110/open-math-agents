import OMAStatements.S_mo_211961
import Mathlib

/-!
The determinant descends through both relations and separates a reflection
from the identity. Quaternion conjugation acts transitively on the imaginary
unit sphere, and the stabilizer of i is the complex unit circle.
-/

open scoped Quaternion in
open OMA.S_mo_211961 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_211961.main := by
  classical
  have realdet (n) (M : U n) : (realify n M.val).det = 1 := by
    let A := (M.val.map Complex.re).map Complex.ofReal
    let B := (M.val.map Complex.im).map Complex.ofReal
    let J : Matrix (Fin n) (Fin n) ℂ := Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)
    let L : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℂ := fromBlocks 1 J 0 1
    have e : (realify n M.val).map Complex.ofReal = fromBlocks A (-B) B A := by
      ext (i | i) (j | j) <;> simp [realify, A, B]
    have h₁ : A + Complex.I • B = M.val := by
      ext i j
      apply Complex.ext <;> simp [A, B]
    have h₂ : A + -(Complex.I • B) = M.val.map (starRingEnd ℂ) := by
      ext i j
      apply Complex.ext <;> simp [A, B]
    have H : L * fromBlocks A (-B) B A =
        fromBlocks M.val 0 B (M.val.map (starRingEnd ℂ)) * L := by
      unfold L
      rw [fromBlocks_multiply, fromBlocks_multiply, ← h₂, ← h₁]
      simp [J, smul_add, smul_smul, Complex.I_mul_I,
        add_comm]
    have dl : L.det = 1 := by simp [L]
    have d := congrArg Matrix.det H
    rw [det_mul, det_mul, dl, one_mul, mul_one, det_fromBlocks_zero₁₂,
      show (M.val.map (starRingEnd ℂ)).det = (starRingEnd ℂ) M.val.det from
        ((starRingEnd ℂ).map_det M.val).symm] at d
    apply Complex.ofReal_injective
    change Complex.ofRealHom (realify n M.val).det = Complex.ofReal 1
    rw [RingHom.map_det]
    change ((realify n M.val).map Complex.ofReal).det = _
    rw [e, d, Complex.ofReal_one]
    exact (Matrix.det_of_mem_unitary M.property).2
  have stable (n) (A : O n) : (stabMatrix n A.val).det = A.val.det := by
    let f : ((Fin n ⊕ Fin n) ⊕ Bool) → (Fin (n+1) ⊕ Fin (n+1))
      | .inl (.inl i) => .inl i.castSucc
      | .inl (.inr i) => .inr i.castSucc
      | .inr false => .inl (Fin.last n)
      | .inr true => .inr (Fin.last n)
    have inj : Function.Injective f := by
      rintro ((i|i)|(_|_)) ((j|j)|(_|_)) <;> simp [f] <;> exact Ne.symm (Fin.castSucc_ne_last _)
    let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj, by simp; omega⟩)
    have h : (stabMatrix n A.val).submatrix e e =
        fromBlocks A.val 0 0 (1 : Matrix Bool Bool ℝ) := by
      ext ((i|i)|(_|_)) ((j|j)|(_|_)) <;>
        simp [e, f, stabMatrix]
    rw [← det_submatrix_equiv_self e, h, det_fromBlocks_zero₂₁, det_one, mul_one]
  let S := {r : ℝ // r = 1 ∨ r = -1}
  have : Finite S := by
    have h : Set.Finite {r : ℝ | r = 1 ∨ r = -1} := by
      exact Set.toFinite ({1,-1} : Set ℝ)
    exact h
  let d (n) (A : O n) : S := ⟨A.val.det, by
    have h := (Matrix.det_of_mem_unitary A.property).2
    change A.val.det * A.val.det = 1 at h
    exact sq_eq_one_iff.mp (by rw [sq, h])⟩
  have cd (n) : Continuous (d n) := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.matrix_det
  have descend (n) (A B : O n) (h : ouRel n A B) : d n A = d n B := by
    obtain ⟨M, h⟩ := h
    apply Subtype.ext
    change A.val.det = B.val.det
    rw [← h, det_mul, realdet, mul_one]
  let D : BottOU → S := Quot.lift (fun p : Σ n, O n => d p.1 p.2) (by
    intro x y h
    cases h with
    | step A B h =>
      apply Subtype.ext
      change A.val.det = B.val.det
      rw [← h, stable]
    | rightU A B M h => exact descend _ _ _ ⟨M,h⟩)
  have cD : Continuous D := by
    apply continuous_coinduced_dom.mpr
    exact continuous_sigma_iff.mpr cd
  have sep (n : ℕ) (hn : 1 ≤ n) : ∃ A B : O n, d n A ≠ d n B := by
    let i : Fin n ⊕ Fin n := .inl ⟨0, hn⟩
    let v := fun j => if j = i then (-1 : ℝ) else 1
    have h : diagonal v ∈ Matrix.orthogonalGroup _ ℝ := by
      rw [mem_orthogonalGroup_iff, diagonal_transpose, diagonal_mul_diagonal]
      ext j k
      by_cases hj : j = i <;> simp [diagonal_apply, Matrix.one_apply, v, hj]
    refine ⟨1, ⟨diagonal v, h⟩, fun he => ?_⟩
    have eq : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ).det = (diagonal v).det :=
      congrArg Subtype.val he
    rw [det_one, det_diagonal] at eq
    norm_num [v, Finset.prod_ite_eq'] at eq
  have result {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
      (q : C(X,Y)) (g : Y → S) (hg : Continuous g) (a b : X) (h : g (q a) ≠ g (q b)) :
      (∃ x y, ConnectedComponents.mk (q x) ≠ ConnectedComponents.mk (q y)) ∧
        ∀ y, ¬ ContinuousMap.Homotopic q (ContinuousMap.const X y) := by
    refine ⟨⟨a,b, fun he => h (hg.image_eq_of_connectedComponent_eq _ _
      (ConnectedComponents.coe_eq_coe.mp he))⟩, ?_⟩
    rintro y ⟨H⟩
    have eq (x) : g (q x) = g y := by
      have hh : Continuous (fun t : unitInterval => g (H (t,x))) :=
        hg.comp (H.continuous.comp (continuous_id.prodMk continuous_const))
      have e := PreconnectedSpace.constant (inferInstance : PreconnectedSpace unitInterval)
        hh (x := 0) (y := 1)
      simpa using e
    exact h ((eq a).trans (eq b).symm)
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    obtain ⟨a,b,h⟩ := sep n hn
    exact result (quotMap n) (Quot.lift (d n) (descend n))
      (continuous_coinduced_dom.mpr (cd n)) a b h
  · obtain ⟨a,b,h⟩ := sep 1 le_rfl
    exact result bottQuotMap D cD (Quot.mk stabRel ⟨1,a⟩) (Quot.mk stabRel ⟨1,b⟩) h
  · clear result sep cD D descend cd d this S stable realdet
    let i : Quaternion ℝ := ⟨0,1,0,0⟩
    have prod (a b : Quaternion ℝ) : a * b =
        ⟨a.re*b.re-a.imI*b.imI-a.imJ*b.imJ-a.imK*b.imK,
         a.re*b.imI+a.imI*b.re+a.imJ*b.imK-a.imK*b.imJ,
         a.re*b.imJ-a.imI*b.imK+a.imJ*b.re+a.imK*b.imI,
         a.re*b.imK+a.imI*b.imJ-a.imJ*b.imI+a.imK*b.re⟩ :=
      Quaternion.ext _ _ (Quaternion.re_mul a b) (Quaternion.imI_mul a b)
        (Quaternion.imJ_mul a b) (Quaternion.imK_mul a b)
    have ii : i * i = -1 := by rw [prod]; ext <;> norm_num [i]
    have si : star i = -i := Quaternion.star_eq_neg.mpr rfl
    have rev (q : Sp1) : star q.val * q.val = 1 :=
      mul_eq_one_comm.mp q.property
    have comm (u : Quaternion ℝ) : u * i = i * u ↔ u.imJ = 0 ∧ u.imK = 0 := by
      rw [prod, prod]
      constructor
      · intro h
        have h₁ := congrArg (fun z : Quaternion ℝ => z.imJ) h
        have h₂ := congrArg (fun z : Quaternion ℝ => z.imK) h
        simp [i] at h₁ h₂
        constructor <;> linarith
      · rintro ⟨hj,hk⟩
        ext <;> simp [i, hj, hk]
    let H (q : Sp1) : PureUnitQuat := ⟨hopfVal q.val, by
      change (q.val * i * star q.val).re = 0 ∧ _ * star (q.val * i * star q.val) = 1
      constructor
      · apply Quaternion.star_eq_neg.mp
        rw [star_mul, star_mul, star_star, si, neg_mul, mul_neg, mul_assoc]
      · change q.val * i * star q.val * star (q.val * i * star q.val) = 1
        rw [star_mul, star_mul, star_star, ← mul_assoc, ← mul_assoc, mul_assoc _ (star q.val),
          rev, mul_one, mul_assoc _ i, si, mul_neg, ii, neg_neg, mul_one, q.property]⟩
    have cH : Continuous H := by
      apply Continuous.subtype_mk
      exact (continuous_subtype_val.mul continuous_const).mul continuous_subtype_val.star
    have rel (p q : Sp1) : sp1Rel p q ↔ H p = H q := by
      constructor
      · rintro ⟨u,hu⟩
        apply Subtype.ext
        change p.val * i * star p.val = q.val * i * star q.val
        rw [← hu, star_mul, mul_assoc p.val u.val i, (comm _).mpr u.property.2,
          ← mul_assoc, ← mul_assoc, mul_assoc _ u.val, u.property.1, mul_one]
      · intro e
        have he : p.val * i * star p.val = q.val * i * star q.val := congrArg Subtype.val e
        refine ⟨⟨star p.val * q.val, ?_, (comm _).mp ?_⟩, ?_⟩
        · rw [star_mul, star_star, ← mul_assoc, mul_assoc _ q.val, q.property, mul_one, rev]
        · calc
            star p.val * q.val * i = star p.val * (q.val * i * star q.val) * q.val := by
              simp only [mul_assoc, rev, mul_one]
            _ = i * (star p.val * q.val) := by
              rw [← he, ← mul_assoc, ← mul_assoc, rev, one_mul, mul_assoc]
        · rw [← mul_assoc, p.property, one_mul]
    let F : Sp1ModU1 → PureUnitQuat := Quot.lift H (fun p q => (rel p q).mp)
    have cf : Continuous F := continuous_coinduced_dom.mpr cH
    have hf : Function.Injective F := by
      intro a b
      induction a using Quot.inductionOn with
      | _ p =>
        induction b using Quot.inductionOn with
        | _ q => exact fun h => Quot.sound ((rel p q).mpr h)
    have norm (x : Quaternion ℝ) : x * star x = 1 ↔ ‖x‖ = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]
      constructor
      · intro h
        have e : ‖x‖ * ‖x‖ = 1 := congrArg (fun z : Quaternion ℝ => z.re) h
        nlinarith [norm_nonneg x]
      · intro h
        rw [h, one_mul, Quaternion.coe_one]
    have onto : Function.Surjective F := by
      intro v
      have vv := v.property.2
      rw [Quaternion.star_eq_neg.mpr v.property.1, mul_neg, neg_eq_iff_eq_neg] at vv
      have ex : ∃ x : Quaternion ℝ, x ≠ 0 ∧ x * i = v.val * x := by
        by_cases h : v.val + i = 0
        · have e := eq_neg_of_add_eq_zero_left h
          let j : Quaternion ℝ := ⟨0,0,1,0⟩
          refine ⟨j, fun he => ?_, ?_⟩
          · have : (1 : ℝ) = 0 := congrArg (fun z : Quaternion ℝ => z.imJ) he
            exact one_ne_zero this
          · let m : Quaternion ℝ := ⟨0,-1,0,0⟩
            have hm : -i = m := by
              apply Quaternion.ext
              · exact (neg_zero : -(0 : ℝ) = 0)
              · rfl
              · exact (neg_zero : -(0 : ℝ) = 0)
              · exact (neg_zero : -(0 : ℝ) = 0)
            rw [e, hm, prod, prod]
            ext <;> norm_num [i,j,m]
        · exact ⟨v.val + i,h, by rw [add_mul, mul_add, vv, ii, add_comm]⟩
      obtain ⟨x,hx,he⟩ := ex
      let q : Sp1 := ⟨‖x‖⁻¹ • x, (norm _).mpr (by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩
      have eq : q.val * i = v.val * q.val := by
        change (‖x‖⁻¹ • x) * i = v.val * (‖x‖⁻¹ • x)
        rw [smul_mul_assoc, mul_smul_comm, he]
      refine ⟨sp1QuotMap q, Subtype.ext ?_⟩
      change q.val * i * star q.val = v.val
      rw [eq, mul_assoc, q.property, mul_one]
    have compact : IsCompact {x : Quaternion ℝ | x * star x = 1} := by
      simpa only [Metric.sphere, dist_zero_right, norm] using
        isCompact_sphere (0 : Quaternion ℝ) 1
    have : CompactSpace Sp1 := isCompact_iff_compactSpace.mp compact
    have : CompactSpace Sp1ModU1 :=
      Function.Surjective.compactSpace sp1QuotMap.continuous (fun x => Quot.exists_rep x)
    have : T2Space PureUnitQuat := by unfold PureUnitQuat; infer_instance
    exact ⟨(Equiv.ofBijective F ⟨hf,onto⟩).toHomeomorphOfContinuousClosed cf cf.isClosedMap,
      fun _ => rfl⟩
