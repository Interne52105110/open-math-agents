import OMAStatements.S_mo_267254
import Mathlib

/-!
Compare representatives by subtraction. For the strict example project a product
onto its first factor, allowing the second factor only from degree two.
-/

open OMA.S_mo_267254 in
theorem OMA.solution : type_of% @OMA.S_mo_267254.main := by
  have diff {n : ℕ} {A M : Type} [CommRing A] [CommRing M]
      {a : GradedRing n A} {m : GradedRing n M} (f : GradedHom a m)
      (x y : A) (h : f.toFun x = f.toFun y) : f.toFun (x - y) = 0 := by
    suffices f.toFun (x - y) + f.toFun y = 0 + f.toFun y from add_right_cancel this
    rw [← f.map_add, sub_add_cancel, zero_add, h]
  have piece (n : ℕ) (A M : Type) [CommRing A] [CommRing M]
      (a : GradedRing n A) (m : GradedRing n M) (f : GradedHom a m) (χ : Fin n → ℕ) :
      PieceInjective f χ ↔ ∀ x, a.grade χ x → f.toFun x = 0 → quiverIdeal f x := by
    constructor
    · intro h x hx he
      have hh : idealRel f x 0 := Quotient.exact (h _ _ ⟨x, hx, rfl⟩
        ⟨0, a.zero_mem χ, rfl⟩ (he.trans f.map_zero.symm))
      rwa [idealRel, sub_zero] at hh
    · rintro h _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ he
      apply Quotient.sound
      exact h (x - y) (by rw [sub_eq_add_neg]; exact a.add_mem χ hx (a.neg_mem χ hy))
        (diff f x y he)
  let m : GradedRing 1 ℤ := {
    grade := fun _ _ => True
    zero_mem := fun _ => trivial
    add_mem := fun _ _ _ _ _ => trivial
    neg_mem := fun _ _ _ => trivial
    mul_mem := fun _ _ _ _ _ _ => trivial }
  refine ⟨?_, piece, ?_, ?_, ?_, ?_⟩
  · intro n i l j hi hj k
    unfold addChar intervalChar
    split_ifs <;> omega
  · intro n A M _ _ a b f
    constructor
    · intro h x hx
      have hh : idealRel f x 0 := Quotient.exact (h (Quotient.mk (idealSetoid f) x)
        (Quotient.mk (idealSetoid f) 0) (hx.trans f.map_zero.symm))
      rwa [idealRel, sub_zero] at hh
    · intro h q r
      refine Quotient.inductionOn₂ q r ?_
      intro x y he
      exact Quotient.sound (h _ (diff f x y he))
  · intro n A M _ _ a b f i j hi hj
    have inj := (piece n A M a b f (intervalChar n i j)).mpr
      (fun _ hx he => IdealGen.gen ⟨he, i, j, hi, hj, hx⟩)
    refine ⟨inj, ?_⟩
    intro sur y hy
    obtain ⟨x, hx, he⟩ := sur y hy
    have hq : quotGrade f (intervalChar n i j) (Quotient.mk (idealSetoid f) x) :=
      ⟨x, hx, rfl⟩
    exact ⟨_, hq, he, fun q hq' e => inj _ _ hq' hq (e.trans he.symm)⟩
  · let a : GradedRing 1 (ℤ × ℤ) := {
      grade := fun c x => c 0 < 2 → x.2 = 0
      zero_mem := fun _ _ => rfl
      add_mem := by
        intro c x y hx hy hc
        exact (congrArg₂ (· + ·) (hx hc) (hy hc)).trans (zero_add _)
      neg_mem := by
        intro c x hx hc
        exact (congrArg Neg.neg (hx hc)).trans neg_zero
      mul_mem := by
        intro c d x y hx _ hc
        unfold addChar at hc
        change x.2 * y.2 = 0
        rw [hx (by omega), zero_mul] }
    let f : GradedHom a m := ⟨Prod.fst, rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ _ => trivial⟩
    have vanish (x : ℤ × ℤ) (hx : quiverIdeal f x) : x = 0 := by
      induction hx with
      | zero => rfl
      | gen hg =>
        obtain ⟨he, i, j, _, _, h⟩ := hg
        exact Prod.ext he (h (by unfold intervalChar; split <;> decide))
      | add _ _ h g => rw [h, g, zero_add]
      | mul _ _ h => rw [h, mul_zero]
    refine ⟨ℤ × ℤ, ℤ, inferInstance, inferInstance, a, m, f,
      ⟨(1, 0), fun _ => rfl, by exact one_ne_zero⟩, ?_, ?_⟩
    · apply (piece _ _ _ a m f _).mpr
      intro x hx he
      have e : x = 0 := Prod.ext he (hx (by decide))
      rw [e]
      exact IdealGen.zero
    · intro h
      have e := vanish (0, 1) ((piece _ _ _ a m f _).mp h _ (by intro h'; change 2 < 2 at h'; omega) rfl)
      exact one_ne_zero (congrArg Prod.snd e)
  · let f : GradedHom m m := ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => trivial⟩
    refine ⟨ℤ, ℤ, inferInstance, inferInstance, m, m, f, ⟨1, trivial, one_ne_zero⟩,
      ⟨1, trivial, one_ne_zero⟩, ?_⟩
    intro c
    apply (piece _ _ _ m m f c).mpr
    intro x _ he
    change x = 0 at he
    rw [he]
    exact IdealGen.zero
