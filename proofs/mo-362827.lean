import OMAStatements.S_mo_362827
import Mathlib

/-!
Factor through degree zero and apply functoriality. The Laurent coefficient
at minus one vanishes on boundaries and detects a class killed by Frobenius.
-/

open OMA.S_mo_362827 in
theorem OMA.solution : type_of% @OMA.S_mo_362827.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A D
    let π : CochainMap D.Ω (degZeroComplex A (D.Ω.obj 0)) := {
      f := fun n => match n with
        | 0 => A.id _
        | n + 1 => A.zero (D.Ω.obj (n + 1)) A.zeroObj
      comm := by
        intro n
        exact (A.hom_to_zeroObj _).trans (A.hom_to_zeroObj _).symm }
    let j : CochainMap (degZeroComplex A (D.Ω.obj 0)) D.Ω := {
      f := fun n => match n with
        | 0 => D.F.f 0
        | n + 1 => A.zero A.zeroObj (D.Ω.obj (n + 1))
      comm := by
        intro n
        cases n with
        | zero =>
          change A.comp (D.Ω.d 0) (D.F.f 0) =
            A.comp (A.zero A.zeroObj (D.Ω.obj 1)) (A.zero (D.Ω.obj 0) A.zeroObj)
          rw [D.F.comm, D.F_pos_zero, A.zero_comp, A.zero_comp]
        | succ n => exact (A.hom_from_zeroObj _).trans (A.hom_from_zeroObj _).symm }
    have e : CochainMap.comp j π = D.F := by
      have ext {f g : CochainMap D.Ω D.Ω} (h : f.f = g.f) : f = g := by
        cases f; cases g; congr
      apply ext
      funext n
      cases n with
      | zero => exact A.comp_id _
      | succ n => exact (A.zero_comp _).trans (D.F_pos_zero n).symm
    refine ⟨⟨π, j, e⟩, ?_⟩
    intro H n
    have eq := (H.map_comp n j π).symm.trans (congrArg (H.map n) e)
    refine ⟨⟨_, _, eq⟩, ?_⟩
    intro hz
    have h : H.map n π = A.zero _ _ := by
      calc
        _ = A.comp (A.id _) (H.map n π) := (A.id_comp _).symm
        _ = _ := by rw [show A.id _ = _ from hz, A.zero_comp]
    rw [← eq, h, A.comp_zero]
  · intro k
    have hp (x : k.Carrier) : npow k k.p x = x := by
      refine Eq.trans ?_ (k.frob_id x)
      generalize k.p = n
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (k.mul x) ih
    have hc (x : k.Carrier) : nsmul k k.p x = k.zero := by
      refine Eq.trans ?_ (k.char_p x)
      generalize k.p = n
      induction n with
      | zero => rfl
      | succ n ih => exact congrArg (k.add x) ih
    constructor
    · intro x
      have ext {a b : P1H0dR k} (h : a.f₀ = b.f₀) (g : a.f₁ = b.f₁) : a = b := by
        cases a; cases b; congr
      have h0 : (frobH0 k x).f₀ = x.f₀ := by
        funext n
        change (if n = 0 then npow k k.p (x.f₀ 0) else k.zero) = x.f₀ n
        split
        · subst n; exact hp _
        · rcases lt_or_gt_of_ne ‹n ≠ 0› with h | h
          · exact (x.hf₀ n h).symm
          · rw [x.glue, x.hf₁ n h]
      exact ext h0 ((funext (frobH0 k x).glue).symm.trans (h0.trans (funext x.glue)))
    · refine ⟨fun _ => Quot.mk (P1H2Rel k) (fun _ => k.zero), ?_, fun _ => rfl, ?_⟩
      · intro η
        have h : frobForm2 k η = fun _ => k.zero := by
          funext n
          simp [frobForm2, hc]
        rw [h]
      · let res : P1H2dR k → k.Carrier := Quot.lift (fun f : LaurentPoly k => f (-1))
          (by
            rintro a b ⟨c, h⟩
            have hn := (k.zero_add (k.neg k.zero)).symm.trans (k.add_right_neg _)
            have hd : dLaurent k c.h (-1) = k.zero := rfl
            change a (-1) = b (-1)
            rw [h, dTot1, hd, c.hω₁ _ (by decide), c.hω₀ _ (by decide), hn,
              k.zero_add, k.zero_add, k.add_zero])
        exact ⟨Quot.mk _ (fun _ => k.one), fun e => k.zero_ne_one (congrArg res e)⟩
  · exact ⟨{
      Carrier := Bool
      zero := false
      one := true
      add := xor
      neg := id
      mul := fun a b => a && b
      zero_ne_one := by decide
      add_assoc := by decide
      add_comm := by decide
      zero_add := by decide
      add_zero := by decide
      add_right_neg := by decide
      p := 2
      p_pos := by decide
      char_p := by decide
      frob_id := by decide }⟩
