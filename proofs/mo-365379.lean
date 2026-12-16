import OMAStatements.S_mo_365379
import Mathlib

/-!
The complex line joining a matrix to the identity has only finitely many
singular parameters. A path around them kills every scalar generator.
-/

open OMA.S_mo_365379 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_365379.main := by
  have trivialClass (g : Generator ℂ) : classOf g = 0 := by
    obtain ⟨n, x⟩ := g
    let y : MatUnit ℂ n := ⟨1, isUnit_one⟩
    let M : Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
      Matrix.of fun i j => C (x.val i j) + X * C (y.val i j - x.val i j)
    let F (z : ℂ) := (evalRingHom z).mapMatrix M
    have h0 : F 0 = x.val := by
      ext i j
      simp [F, M, RingHom.mapMatrix_apply]
    have h1 : F 1 = y.val := by
      ext i j
      simp [F, M, RingHom.mapMatrix_apply]
    have hu (z : ℂ) : ¬ M.det.IsRoot z ↔ IsUnit (F z) := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
      change (evalRingHom z) M.det ≠ 0 ↔ _
      rw [RingHom.map_det]
    have a := (hu 0).mpr (by rw [h0]; exact x.property)
    have b := (hu 1).mpr (by rw [h1]; exact y.property)
    have hn : M.det ≠ 0 := by
      intro he
      apply a
      rw [he]
      exact eval_zero
    have hc := (finite_setOfPred_isRoot hn).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)
    obtain ⟨p, hp⟩ := hc.joinedIn 0 a 1 b
    have cf : Continuous F := by
      apply continuous_matrix
      intro i j
      exact (M i j).continuous
    let q : Path x y :=
      { toFun := fun t => ⟨F (p t), (hu _).mp (hp t)⟩
        continuous_toFun := (cf.comp p.continuous).subtype_mk _
        source' := Subtype.ext (by change F (p 0) = _; rw [p.source, h0])
        target' := Subtype.ext (by change F (p 1) = _; rw [p.target, h1]) }
    apply (QuotientAddGroup.eq_zero_iff (N := relations ℂ) (FreeAbelianGroup.of ⟨n, x⟩)).mpr
    have r : FreeAbelianGroup.of (⟨n, x⟩ : Generator ℂ) -
        FreeAbelianGroup.of ⟨n, y⟩ ∈ relations ℂ :=
      AddSubgroup.subset_closure (k := {r | K11Relation ℂ r}) (K11Relation.homotopy x y q)
    have s : FreeAbelianGroup.of (⟨n, y⟩ : Generator ℂ) ∈ relations ℂ :=
      AddSubgroup.subset_closure (k := {r | K11Relation ℂ r}) (K11Relation.identity n)
    simpa only [sub_add_cancel] using (relations ℂ).add_mem r s
  intro A _
  refine ⟨0, fun x => (trivialClass (scalarMatrix x)).symm, ?_⟩
  ext
  simp
