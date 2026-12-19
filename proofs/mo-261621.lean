import OMAStatements.S_mo_261621
import Mathlib

/-!
Disproof. Take `k = ℝ` and the constant cocubical complex `pointForms` (`ℝ` in degree `0`).
In total degree `0` the face relations of the literal coend kill every generator `w ⊗ b`:
for `W = X 0 * rename succ w` one has `face_0^1 W = w` and `face_0^0 W = 0`, while the
coefficient face maps are identities. Hence the coend relations are everything in degree `0`
and `CoendH 0` is trivial, whereas `NormH 0` contains the nonzero class of `1 ∈ ℝ`.
-/

open OMA.S_mo_261621 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261621.main) := by
  intro h
  obtain ⟨e⟩ := h ℝ pointForms 0
  have hfc : ∀ (n q : ℕ) (i : Fin (n + 1)) (c : Bool) (b : Coeff ℝ pointForms n q),
      faceCoeff ℝ pointForms q i c b = b := fun _ _ _ _ _ => rfl
  have hface : ∀ (n : ℕ) (f : MvPolynomial (Fin n) ℝ) (c : Bool),
      faceEval ℝ (0 : Fin (n + 1)) c (MvPolynomial.X 0 * MvPolynomial.rename Fin.succ f) =
        (if c then 1 else 0) * f := by
    intro n f c
    simp only [faceEval, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_rename,
      Fin.insertNth_zero', Fin.cons_zero, Fin.cons_comp_succ, MvPolynomial.aeval_X_left_apply]
  have hgen : ∀ (n : ℕ) (a : OMA.S_mo_261621.Grade 0) (t : FormTensor ℝ pointForms n a.val.1 a.val.2),
      coendIn ℝ pointForms 0 n a t ∈ coendRels ℝ pointForms 0 := by
    intro n a t
    obtain ⟨⟨p, q⟩, hpq⟩ := a
    have hpq' : p + q = 0 := hpq
    obtain rfl : p = 0 := by omega
    obtain rfl : q = 0 := by omega
    revert t
    change ∀ t : TensorProduct ℝ (Forms ℝ n 0) (Coeff ℝ pointForms n 0),
      coendIn ℝ pointForms 0 n ⟨(0, 0), hpq⟩ t ∈ coendRels ℝ pointForms 0
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | tmul w b =>
      obtain ⟨W, hW1, hW0⟩ : ∃ W : Forms ℝ (n + 1) 0,
          faceForm ℝ 0 (0 : Fin (n + 1)) true W = w ∧
          faceForm ℝ 0 (0 : Fin (n + 1)) false W = 0 := by
        refine ⟨fun _ => MvPolynomial.X 0 * MvPolynomial.rename Fin.succ
          (w ⟨∅, Finset.card_empty⟩), ?_, ?_⟩
        · funext s
          obtain rfl : s = ⟨∅, Finset.card_empty⟩ :=
            Subtype.ext (Finset.card_eq_zero.mp s.property)
          have h1 := hface n (w ⟨∅, Finset.card_empty⟩) true
          rw [if_pos rfl, one_mul] at h1
          exact h1
        · funext s
          obtain rfl : s = ⟨∅, Finset.card_empty⟩ :=
            Subtype.ext (Finset.card_eq_zero.mp s.property)
          have h1 := hface n (w ⟨∅, Finset.card_empty⟩) false
          rw [if_neg (by decide), zero_mul] at h1
          exact h1
      have hmem : ∀ c : Bool,
          coendIn ℝ pointForms 0 n ⟨(0, 0), hpq⟩
              (TensorProduct.tmul ℝ (faceForm ℝ 0 (0 : Fin (n + 1)) c W) b) -
            coendIn ℝ pointForms 0 (n + 1) ⟨(0, 0), hpq⟩
              (TensorProduct.tmul ℝ W (faceCoeff ℝ pointForms 0 (0 : Fin (n + 1)) c b)) ∈
            coendRels ℝ pointForms 0 := fun c =>
        Submodule.subset_span (Or.inl ⟨n, ⟨(0, 0), hpq⟩, 0, c, W, b, rfl⟩)
      have hs := Submodule.sub_mem _ (hmem true) (hmem false)
      rw [hW1, hW0, hfc, hfc, TensorProduct.zero_tmul, map_zero,
        show ∀ x y : CoendFree ℝ pointForms 0, x - y - (0 - y) = x from
          fun x y => by abel] at hs
      exact hs
  have htop : ∀ x : CoendFree ℝ pointForms 0, x ∈ coendRels ℝ pointForms 0 := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | add x y hx hy => exact Submodule.add_mem _ hx hy
    | of n y =>
      induction y using DirectSum.induction_on with
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add y1 y2 h1 h2 => rw [map_add]; exact Submodule.add_mem _ h1 h2
      | of a t => exact hgen n a t
  have hall : ∀ u : CoendH ℝ pointForms 0, u = 0 := by
    intro u
    unfold CoendH presentedH at u
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ u
    exact (Submodule.Quotient.mk_eq_zero _).mpr
      (Submodule.mem_comap.mpr (Submodule.mem_sup_left (htop _)))
  obtain ⟨v0, hv0⟩ : ∃ v : Coeff ℝ pointForms 0 0, v ≠ 0 := ⟨(1 : ℝ), (one_ne_zero : (1 : ℝ) ≠ 0)⟩
  have hx : (DirectSum.lof ℝ (OMA.S_mo_261621.Grade 0)
      (fun a => Coeff ℝ pointForms a.val.1 a.val.2) ⟨(0, 0), rfl⟩ v0 :
        OMA.S_mo_261621.Total ℝ (Coeff ℝ pointForms) 0) ∈ normCycles ℝ pointForms 0 := by
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · intro n q hnq _
      omega
    · rw [LinearMap.mem_ker]
      simp [normDiff, totalDiff]
      show DirectSum.lof ℝ (OMA.S_mo_261621.Grade 1)
          (fun a => Coeff ℝ pointForms a.val.1 a.val.2) (hNext ⟨(0, 0), rfl⟩) (v0 - v0) +
        DirectSum.lof ℝ (OMA.S_mo_261621.Grade 1)
          (fun a => Coeff ℝ pointForms a.val.1 a.val.2) (vNext ⟨(0, 0), rfl⟩) 0 = 0
      rw [sub_self, map_zero]
      exact (add_zero _).trans (map_zero _)
  have hne : (Submodule.Quotient.mk ⟨_, hx⟩ : NormH ℝ pointForms 0) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    intro hz
    have hz' : (DirectSum.lof ℝ (OMA.S_mo_261621.Grade 0)
        (fun a => Coeff ℝ pointForms a.val.1 a.val.2) ⟨(0, 0), rfl⟩ v0 :
          OMA.S_mo_261621.Total ℝ (Coeff ℝ pointForms) 0) = 0 := (Submodule.mem_bot ℝ).mp hz
    have h3 := congrArg (fun y : OMA.S_mo_261621.Total ℝ (Coeff ℝ pointForms) 0 =>
      y ⟨(0, 0), rfl⟩) hz'
    simp only [DirectSum.lof_apply, DirectSum.zero_apply] at h3
    exact hv0 h3
  obtain ⟨x0, hx0⟩ : ∃ x0 : NormH ℝ pointForms 0, x0 ≠ 0 := ⟨_, hne⟩
  have h0 : e.symm x0 = 0 := hall _
  exact hx0 (by rw [← e.apply_symm_apply x0, h0, map_zero])
