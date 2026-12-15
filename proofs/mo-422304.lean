import OMAStatements.S_mo_422304
import Mathlib

/-!
Use evaluation at the identity for coinduction and project product cocycles.
Twice the identity mass gives a locally trivial class of augmentation two.
-/

open OMA.S_mo_422304 in
theorem OMA.solution : type_of% @OMA.S_mo_422304.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G e M _ he ht hf c
    have hz : c.toFun G.one = M.A.zero := by
      have h := c.cocycle_law G.one G.one
      rw [G.one_mul, M.act_one] at h
      have k := congrArg (M.A.add (M.A.neg (c.toFun G.one))) h
      rw [← M.A.add_assoc, M.A.neg_add_cancel, M.A.zero_add] at k
      exact k.symm
    refine ⟨M.A.zero, fun g => ?_⟩
    rw [ht, M.A.add_comm, M.A.neg_add_cancel]
    apply hf
    have hp : ∀ n, abNsmul M.A n (c.toFun g) = c.toFun (grpPow G g n) := by
      intro n
      induction n with
      | zero => exact hz.symm
      | succ n ih => rw [abNsmul, ih, grpPow, c.cocycle_law, ht]
    rw [hp, he, hz]
  · intro H G i M hm c
    let f := fun (g x : G.carrier) => (c.toFun g).val x
    have law (g h x) : f (G.mul g h) x = M.A.add (f g x) (f h (G.mul x g)) := by
      unfold f
      rw [c.cocycle_law]
      rfl
    have eqv (g h x) : f g (G.mul (i.toFun h) x) = M.act h (f g x) :=
      (c.toFun g).property h x
    let d : Cocycle1 M := ⟨fun h => f (i.toFun h) G.one, by
      intro a b
      rw [i.map_mul, law, G.one_mul, ← eqv, G.mul_one]⟩
    obtain ⟨m, hm'⟩ := hm d
    have h (a) : f (i.toFun a) G.one = M.A.add (M.act a m) (M.A.neg m) := hm' a
    refine ⟨⟨fun x => M.A.add (f x G.one) m, ?_⟩, ?_⟩
    · intro a x
      dsimp only
      rw [law, G.one_mul, h, show f x (i.toFun a) = M.act a (f x G.one) by simpa only [G.mul_one] using eqv x a G.one]
      rw [M.act_add, M.A.add_comm (M.act a m), M.A.add_assoc (M.A.neg m),
        M.A.add_comm (M.A.neg m), M.A.add_assoc, M.A.neg_add_cancel, M.A.add_zero,
        M.A.add_comm]
    · intro g
      apply Subtype.ext
      funext x
      change f g x = M.A.add (M.A.add (f (G.mul x g) G.one) m)
        (M.A.neg (M.A.add (f x G.one) m))
      rw [law, G.one_mul, M.A.add_comm (f x G.one), M.A.add_assoc (f g x) (f x G.one) m,
        M.A.add_assoc, M.A.add_comm _ (M.A.neg _), M.A.neg_add_cancel, M.A.add_zero]
  · intro G A B ha hb c
    obtain ⟨a, h⟩ := ha ⟨fun g => (c.toFun g).1, fun g k => congrArg Prod.fst (c.cocycle_law g k)⟩
    obtain ⟨b, k⟩ := hb ⟨fun g => (c.toFun g).2, fun g k => congrArg Prod.snd (c.cocycle_law g k)⟩
    exact ⟨(a,b), fun g => Prod.ext (h g) (k g)⟩
  · let t := fun x : Bool × Bool => if x = (false,false) then (2 : ℤ) else 0
    let c : Cocycle1 augLatticeV4 := {
      toFun := fun g => ⟨fun x => t (v4Grp.mul g x) - t x, by
        rcases g with ⟨a,b⟩
        cases a <;> cases b <;> rfl⟩
      cocycle_law := by
        intro g h
        apply Subtype.ext
        funext x
        change t (v4Grp.mul (v4Grp.mul g h) x) - t x =
          (t (v4Grp.mul g x) - t x) + (t (v4Grp.mul h (v4Grp.mul g x)) - t (v4Grp.mul g x))
        have comm : v4Grp.mul g h = v4Grp.mul h g := by
          rcases g with ⟨a,b⟩
          rcases h with ⟨d,e⟩
          cases a <;> cases b <;> cases d <;> cases e <;> rfl
        rw [comm, v4Grp.mul_assoc h g x]
        omega }
    refine ⟨c, ?_, ?_⟩
    · rintro ⟨⟨m,hm⟩, h⟩
      unfold v4Sum at hm
      have k (g : Bool × Bool) : t g - 2 = m g + -m (false,false) := by
        have u := congrArg (fun z : augLatticeV4.A.carrier => z.val (false,false)) (h g)
        change t (v4Grp.mul g v4Grp.one) - 2 = m (v4Grp.mul g v4Grp.one) + -m (false,false) at u
        rwa [v4Grp.mul_one g] at u
      have a := k (true,false)
      have b := k (false,true)
      have d := k (true,true)
      simp [t] at a b d
      omega
    · intro s
      change Bool × Bool at s
      let m := fun x : Bool × Bool =>
        (if x = (false,false) then (1 : ℤ) else 0) - (if x = s then 1 else 0)
      refine ⟨⟨m, ?_⟩, ?_⟩
      · rcases s with ⟨a,b⟩
        cases a <;> cases b <;> rfl
      · intro g hg; rcases hg with h | h <;> subst g <;> apply Subtype.ext <;> funext x <;>
          rcases x with ⟨a,b⟩ <;> rcases s with ⟨d,e⟩ <;>
          cases a <;> cases b <;> cases d <;> cases e <;> rfl
