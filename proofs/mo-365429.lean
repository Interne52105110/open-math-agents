import OMAStatements.S_mo_365429
import Mathlib

/-!
Free modules are projective. Pull back reduction modulo n along the given map and split the resulting extension. A lift of the identity would send one to an integer killed by n.
-/

open OMA.S_mo_365429 in
theorem OMA.solution : type_of% @OMA.S_mo_365429.main := by
  have lift (A : Type) [AddCommGroup A] (h : IsWhitehead A)
      (n : ℕ) (hn : 0 < n) (f : A →+ ZMod n) :
      ∃ g : A →+ ℤ, ∀ a : A, (g a : ZMod n) = f a := by
    let E : AddSubgroup (A × ℤ) :=
      { carrier := {x | (x.2 : ZMod n) = f x.1}
        zero_mem' := by change ((0 : ℤ) : ZMod n) = f 0; simp
        add_mem' := by
          intro a b ha hb
          change ((a.2 + b.2 : ℤ) : ZMod n) = f (a.1 + b.1)
          rw [Int.cast_add, map_add, show (a.2 : ZMod n) = f a.1 from ha,
            show (b.2 : ZMod n) = f b.1 from hb]
        neg_mem' := by
          intro a ha
          change ((-a.2 : ℤ) : ZMod n) = f (-a.1)
          rw [Int.cast_neg, map_neg, show (a.2 : ZMod n) = f a.1 from ha] }
    let i : ℤ →+ E :=
      { toFun := fun z => ⟨(0, n * z), by
          change ((↑n * z : ℤ) : ZMod n) = f 0
          rw [map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact dvd_mul_right _ _⟩
        map_zero' := by apply Subtype.ext; exact Prod.ext rfl (mul_zero _)
        map_add' := fun a b => Subtype.ext (Prod.ext (zero_add _).symm (mul_add _ a b)) }
    let p : E →+ A := (AddMonoidHom.fst A ℤ).comp E.subtype
    have hi : Function.Injective i := by
      intro a b hab
      exact mul_left_cancel₀ (show (n : ℤ) ≠ 0 by omega)
        (congrArg (fun x : E => x.val.2) hab)
    have hp : Function.Surjective p := by
      intro a
      obtain ⟨z, hz⟩ := ZMod.intCast_surjective (f a)
      exact ⟨⟨(a, z), hz⟩, rfl⟩
    have he : i.range = p.ker := by
      ext x
      constructor
      · rintro ⟨z, rfl⟩
        rfl
      · intro hx
        change x.val.1 = 0 at hx
        have hx' : (x.val.2 : ZMod n) = f x.val.1 := x.property
        rw [hx, map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx'
        obtain ⟨z, hz⟩ := hx'
        exact ⟨z, Subtype.ext (Prod.ext hx.symm hz.symm)⟩
    obtain ⟨s, hs⟩ := h E i p hi hp he
    refine ⟨((AddMonoidHom.snd A ℤ).comp E.subtype).comp s, fun a => ?_⟩
    exact (show ((s a).val.2 : ZMod n) = f (p (s a)) from (s a).property).trans
      (congrArg f (DFunLike.congr_fun hs a))
  refine ⟨?_, lift, ?_⟩
  · intro I E _ i p _ hp _
    obtain ⟨s, hs⟩ := Module.projective_lifting_property p.toIntLinearMap .id hp
    exact ⟨s.toAddMonoidHom, AddMonoidHom.ext (fun x => DFunLike.congr_fun hs x)⟩
  · intro n hn
    constructor
    · intro h
      obtain ⟨g, hg⟩ := lift _ h n hn (AddMonoidHom.id _)
      have hz : (n : ℤ) * g 1 = 0 := by
        rw [← nsmul_eq_mul, ← map_nsmul, nsmul_eq_mul, mul_one,
          (ZMod.natCast_eq_zero_iff n n).mpr dvd_rfl, map_zero]
      have h1 := hg 1
      rw [ (mul_eq_zero.mp hz).resolve_left (by omega), Int.cast_zero] at h1
      exact Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 n).mp (by
        rw [Nat.cast_one]; exact h1.symm))
    · rintro rfl E _ i p _ _ _
      exact ⟨0, AddMonoidHom.ext fun _ => Subsingleton.elim _ _⟩
