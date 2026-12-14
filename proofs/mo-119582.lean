import OMAStatements.S_mo_119582
import Mathlib

/-!
Reflect the second coordinate and translate both coordinates by one half.
The two shifts rule out equality with either sign on the torus.
On exceptional lines the reflection squares to the identity.
-/

open OMA.S_mo_119582 in
theorem OMA.solution : type_of% @OMA.S_mo_119582.main := by
  have one : (1 : ℂ) ∈ gaussianLattice :=
    AddSubgroup.subset_closure (by simp)
  have half : (1 / 2 : ℂ) ∉ gaussianLattice := by
    have realInt (z : ℂ) (hz : z ∈ gaussianLattice) : ∃ n : ℤ, z.re = n := by
      induction hz using AddSubgroup.closure_induction with
      | mem z hz =>
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact ⟨1, by simp⟩
        · exact ⟨0, by simp⟩
      | zero => exact ⟨0, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨a, ha⟩ := hx
        obtain ⟨b, hb⟩ := hy
        exact ⟨a+b, by simp [ha, hb]⟩
      | neg x _ hx =>
        obtain ⟨a, ha⟩ := hx
        exact ⟨-a, by simp [ha]⟩
    intro h
    obtain ⟨n, hn⟩ := realInt _ h
    norm_num at hn
    have e : 2 * n = 1 := by
      exact_mod_cast (show 2 * (n : ℝ) = 1 by linarith)
    omega
  let φ : AffineAutA :=
    { linear := (LinearEquiv.refl ℂ ℂ).prodCongr (LinearEquiv.neg ℂ)
      trans := (1 / 2, 1 / 2)
      preserves_lattice := by
        intro v
        change (v.1 ∈ gaussianLattice ∧ v.2 ∈ gaussianLattice) ↔
          (v.1 ∈ gaussianLattice ∧ -v.2 ∈ gaussianLattice)
        simp }
  have hc (p : AbelianSurface) : φ.toFun (-p) = -φ.toFun p := by
    induction p using QuotientAddGroup.induction_on with
    | _ v =>
      apply QuotientAddGroup.eq.mpr
      change -(φ.linear (-v) + φ.trans) + -(φ.linear v + φ.trans) ∈ abelianLattice
      rw [map_neg, show -(-φ.linear v + φ.trans) + -(φ.linear v + φ.trans) =
        -(φ.trans + φ.trans) by abel]
      apply abelianLattice.neg_mem
      have e : (1 / 2 + 1 / 2 : ℂ) = 1 := by ring
      change (1 / 2 + 1 / 2 : ℂ) ∈ gaussianLattice ∧ (1 / 2 + 1 / 2 : ℂ) ∈ gaussianLattice
      rw [e]
      exact ⟨one, one⟩
  have hi (p : AbelianSurface) : φ.toFun (φ.toFun p) = p := by
    induction p using QuotientAddGroup.induction_on with
    | _ v =>
      apply QuotientAddGroup.eq.mpr
      change -(v.1 + 1 / 2 + 1 / 2) + v.1 ∈ gaussianLattice ∧
        -(-(-v.2 + 1 / 2) + 1 / 2) + v.2 ∈ gaussianLattice
      rw [show -(v.1 + 1 / 2 + 1 / 2) + v.1 = -1 by ring,
        show -(-(-v.2 + 1 / 2) + 1 / 2) + v.2 = 0 by ring]
      exact ⟨gaussianLattice.neg_mem one, gaussianLattice.zero_mem⟩
  have free (p : AbelianSurface) : ¬ (φ.toFun p = p ∨ φ.toFun p = -p) := by
    induction p using QuotientAddGroup.induction_on with
    | _ v =>
      rintro (e | e)
      · change (QuotientAddGroup.mk (φ.linear v + φ.trans) : AbelianSurface) = QuotientAddGroup.mk v at e
        have h := (QuotientAddGroup.eq.mp e.symm).1
        change -v.1 + (v.1 + 1 / 2) ∈ gaussianLattice at h
        rw [neg_add_cancel_left] at h
        exact half h
      · change (QuotientAddGroup.mk (φ.linear v + φ.trans) : AbelianSurface) = QuotientAddGroup.mk (-v) at e
        have h := (QuotientAddGroup.eq.mp e.symm).2
        change - -v.2 + (-v.2 + 1 / 2) ∈ gaussianLattice at h
        rw [neg_add_cancel_left] at h
        exact half h
  refine ⟨φ, hc, hi, ?_, ?_, ?_⟩
  · rintro (q | ⟨p, l⟩)
    · induction q using Quotient.ind with
      | _ x =>
        apply congrArg Sum.inl
        exact Quotient.sound (Or.inl (hi x.val))
    · apply congrArg Sum.inr
      apply Prod.ext
      · exact Subtype.ext (hi p.val)
      · change Projectivization.map φ.linear.toLinearMap φ.linear.injective
          (Projectivization.map φ.linear.toLinearMap φ.linear.injective l) = l
        induction l with
        | h v hv =>
          rw [Projectivization.map_mk, Projectivization.map_mk]
          have e : φ.linear.toLinearMap (φ.linear.toLinearMap v) = v := by
            change (v.1, - -v.2) = v
            simp
          rw [Projectivization.mk_eq_mk_iff']
          exact ⟨1, (one_smul ℂ v).trans e.symm⟩
  · rintro (q | ⟨p, l⟩)
    · induction q using Quotient.ind with
      | _ x =>
        intro h
        exact free x.val (Quotient.exact (Sum.inl.inj h))
    · intro h
      exact free p.val (.inl (congrArg (fun z => z.1.val) (Sum.inr.inj h)))
  · change LinearMap.det (LinearMap.prodMap (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      (-(LinearMap.id : ℂ →ₗ[ℂ] ℂ))) = -1
    rw [LinearMap.det_prodMap, ← neg_one_smul ℂ (LinearMap.id : ℂ →ₗ[ℂ] ℂ),
      LinearMap.det_smul, LinearMap.det_id]
    simp
