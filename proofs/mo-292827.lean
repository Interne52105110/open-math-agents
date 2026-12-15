import OMAStatements.S_mo_292827
import Mathlib

/-!
Transport boundaries back along the inverse chain map and subtract the homotopy.
The two model complexes then reduce to parity and support.
-/

open OMA.S_mo_292827 in
theorem OMA.solution : type_of% @OMA.S_mo_292827.main := by
  have mz {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
    have e := f.map_add A.zero A.zero
    rw [A.zero_add] at e
    have h := congrArg (B.add (B.neg (f.toFun A.zero))) e
    rw [B.add_left_neg, ← B.add_assoc, B.add_left_neg, B.zero_add] at h
    exact h.symm
  have transfer (C D : ChainComplex) (f : ChainMap C D) (g : ChainMap D C)
      (h : ChainHomotopy (chainMapComp g f) (chainMapId C)) (q : ℤ)
      (hd : HomologyZero D q) : HomologyZero C q := by
    obtain ⟨r, rfl⟩ : ∃ r : ℤ, q = r + 1 := ⟨q - 1, by omega⟩
    intro x hx
    have dx := hx r rfl
    change (C.d r).toFun x = _ at dx
    obtain ⟨y, hy⟩ := hd ((f.f (r+1)).toFun x) (by
      intro s hs
      have : s = r := by omega
      subst s
      change (D.d r).toFun ((f.f (r+1)).toFun x) = _
      rw [f.comm, dx, mz])
    let A := C.obj (r+1)
    let T := C.obj (r+1+1)
    let d := C.d (r+1)
    let u := (g.f (r+1+1)).toFun y
    let v := (h.h (r+1)).toFun x
    have e := h.homotopy r x
    rw [dx, mz, (C.obj (r+1)).add_zero] at e
    have ee : A.add (d.toFun u) (A.neg x) = d.toFun v := by
      unfold d u
      rw [g.comm, hy]
      exact e
    refine ⟨T.add (T.neg v) u, ?_⟩
    change d.toFun (T.add (T.neg v) u) = x
    have hv : A.add (d.toFun (T.neg v)) (d.toFun v) = A.zero := by
      rw [← d.map_add, T.add_left_neg, mz]
    have eu : d.toFun u = A.add (d.toFun v) x := by
      rw [← ee, A.add_assoc, A.add_left_neg, A.add_zero]
    rw [d.map_add, eu, ← A.add_assoc, hv, A.zero_add]
  have inv (C D : ChainComplex) (e : ChainHomotopyEquiv C D) (q : ℤ) :
      HomologyZero C q ↔ HomologyZero D q :=
    ⟨transfer D C e.invMap e.toMap e.right_homotopy q,
     transfer C D e.toMap e.invMap e.left_homotopy q⟩
  refine ⟨inv, ?_, ?_, ?_⟩
  · intro n C D e h i hi
    apply (inv C D e _).mpr
    intro x _
    exact ⟨_, (mz (D.d _)).trans (h _ (by omega) x).symm⟩
  · intro C e
    have alt (t : ℕ) : altSignSum t = if t % 2 = 0 then 1 else 0 := by
      induction t with
      | zero => rfl
      | succ t ih => rw [altSignSum, ih]; split <;> split <;> omega
    constructor
    · intro i hi
      apply (inv C _ e _).mpr
      generalize hq : 2 * (0 : ℤ) - i = q at *
      intro x hx
      by_cases h : q < 0
      · refine ⟨(blochWeight0.obj (q+1)).zero, (mz _).trans ?_⟩
        exact Subtype.ext (x.property.resolve_left (by omega)).symm
      by_cases he : (q+1).toNat % 2 = 0
      · refine ⟨⟨x.val, Or.inl (by omega)⟩, Subtype.ext ?_⟩
        change blochCoeff q * (x.val : ℤ) = x.val
        rw [blochCoeff, if_pos (by omega), alt, if_pos he, one_mul]
      · obtain ⟨r, rfl⟩ : ∃ r : ℤ, q = r + 1 := ⟨q-1, by omega⟩
        have dx := congrArg Subtype.val (hx r rfl)
        change blochCoeff r * (x.val : ℤ) = 0 at dx
        rw [blochCoeff, if_pos (by omega), alt, if_pos (by omega), one_mul] at dx
        exact ⟨_, (mz (blochWeight0.d _)).trans (Subtype.ext dx.symm)⟩
    · rw [inv C _ e]
      intro h
      change HomologyZero blochWeight0 0 at h
      obtain ⟨y, hy⟩ := h ⟨1, Or.inl le_rfl⟩ (by
        intro r hr
        have : r = -1 := by omega
        subst r
        apply Subtype.ext
        exact zero_mul (1 : ℤ))
      have bad := congrArg Subtype.val hy
      change (0 : ℤ) * y.val = 1 at bad
      simp at bad
  · intro G C e
    constructor
    · intro i hi
      apply (inv C _ e _).mpr
      intro x _
      exact ⟨((weight1Complex G).obj _).zero,
        Subtype.ext (x.property.resolve_left (by omega)).symm⟩
    · rintro ⟨g, hg⟩ h
      obtain ⟨y, hy⟩ := (inv C _ e _ |>.mp h) ⟨g, Or.inl rfl⟩ (fun _ _ => rfl)
      exact hg (congrArg Subtype.val hy).symm
