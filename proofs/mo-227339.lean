import OMAStatements.S_mo_227339
import Mathlib

/-!
Compare actions by the four possible sign pairs. The underlying map stays fixed.
An element killed by two is its own negative, so twisting fixes its action.
-/

open OMA.S_mo_227339 in
theorem OMA.solution : type_of% @OMA.S_mo_227339.main := by
  have mulTw (G : GaloisGroup) (a b : QuadChar G) (M : OneMotive G) :
      twistOneMotive b (twistOneMotive a M) = twistOneMotive (a.mul b) M := by
    have modEq (N : GaloisAbModule G) :
        twistAbModule b (twistAbModule a N) = twistAbModule (a.mul b) N := by
      unfold twistAbModule
      congr 1
      funext g x
      simp only [QuadChar.mul]
      cases a.val g <;> cases b.val g <;> simp [N.neg_neg]
    have homEq {X A Y B : GaloisAbModule G} (f : GaloisAbHom X A) (g : GaloisAbHom Y B)
        (hx : X = Y) (ha : A = B) (hf : HEq f.toFun g.toFun) : HEq f g := by
      subst Y B
      cases f
      cases g
      simp_all
    unfold twistOneMotive
    rw [OneMotive.mk.injEq]
    exact ⟨modEq M.X, modEq M.A, homEq _ _ (modEq M.X) (modEq M.A) HEq.rfl⟩
  refine ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ => rfl, mulTw, ?_, ?_, ?_⟩
  · intro G a M
    have h : a.mul a = QuadChar.triv G := by
      unfold QuadChar.mul QuadChar.triv
      congr 1
      funext g
      cases a.val g <;> rfl
    rw [mulTw, h]
    rfl
  · intro G a M g hg
    simp [twistOneMotive, twistAbModule, hg]
  · intro G a M g
    have fix (N : GaloisAbModule G) (x : N.Carrier) (hx : N.add x x = N.zero) :
        (twistAbModule a N).act g x = N.act g x := by
      have hn : N.neg x = x := by
        calc
          _ = N.add (N.add x x) (N.neg x) := by rw [hx, N.zero_add]
          _ = x := by rw [N.add_assoc, N.add_neg, N.add_comm, N.zero_add]
      cases h : a.val g <;> simp [twistAbModule, h, ← N.act_neg, hn]
    exact ⟨fix M.A, fix M.X⟩
