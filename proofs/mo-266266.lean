import OMAStatements.S_mo_266266
import Mathlib

/-!
Read a path by appending its last edge to the word for its prefix. Path induction gives multiplicativity and one inverse law. Free monoid induction gives the other.
-/

open OMA.S_mo_266266 Quiver in
theorem OMA.solution : type_of% @OMA.S_mo_266266.main := by
  intro α
  let v : OneObj α := OneObj.pt
  let edge : α → Path v v := fun a => Path.nil.cons a
  let F : ∀ {w : OneObj α}, Path v w → FreeMonoid α :=
    fun {_} p => Quiver.Path.rec (motive := fun _ _ => FreeMonoid α) 1
      (fun {_ _} _ a r => r * FreeMonoid.of a) p
  let G := FreeMonoid.lift edge
  have ind (P : Path v v → Prop) (h : P Path.nil)
      (step : ∀ (p : Path v v) (a : α), P p → P (p.cons a)) (p : Path v v) : P p := by
    have aux (w : OneObj α) (q : Path v w) : ∀ e : w = v, P (e ▸ q) := by
      induction q with
      | nil => intro e; exact h
      | @cons b c q a ih =>
        cases b
        cases c
        intro e
        exact step q a (ih rfl)
    exact aux v p rfl
  have hm (p q : Path v v) : F (p * q) = F p * F q := by
    induction q using ind with
    | h => exact (mul_one (F p)).symm
    | step q a ih =>
      change F (p * q) * FreeMonoid.of a = F p * (F q * FreeMonoid.of a)
      rw [ih, mul_assoc]
  refine ⟨{ toFun := fun p => F p
            invFun := G
            left_inv := ?_
            right_inv := ?_
            map_mul' := hm }, ?_⟩
  · intro p
    induction p using ind with
    | h => exact map_one G
    | step q a ih =>
      change G (F q * FreeMonoid.of a) = _
      rw [map_mul, ih]
      rfl
  · intro w
    change F (G w) = w
    induction w using FreeMonoid.inductionOn with
    | one => rw [map_one]; rfl
    | of a => exact one_mul (FreeMonoid.of a)
    | mul x y hx hy => rw [map_mul, hm, hx, hy]
  · intro a
    exact one_mul (FreeMonoid.of a)
