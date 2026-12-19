import OMAStatements.S_mo_470195
import Mathlib

/-!
Induction gives the exact change in the dot product under a single update.
A nonconstant vector has a nonzero edge difference, so solve in that coordinate.
-/

open OMA.S_mo_470195 in
theorem OMA.solution : type_of% @OMA.S_mo_470195.main := by
  intro K _ n m l r o F connected x
  have dz : ∀ {d : Nat} (y : Fin d → K), dot (fun _ => 0) y = 0 := by
    intro d
    induction d with
    | zero => intro y; rfl
    | succ d ih =>
      intro y
      rw [dot, ih]
      grind
  have dp : ∀ {d : Nat} (a y : Fin d → K) (i : Fin d) (c : K),
      dot a (patch y i c) = dot a y + a i * (c - y i) := by
    intro d
    induction d with
    | zero => intro a y i; exact Fin.elim0 i
    | succ d ih =>
      intro a y i c
      cases i using Fin.cases with
      | zero =>
        have p0 : patch y 0 c 0 = c := if_pos rfl
        have ps : ∀ k : Fin d, patch y 0 c k.succ = y k.succ :=
          fun k => if_neg (Fin.succ_ne_zero k)
        simp only [dot, p0, ps]
        grind
      | succ i =>
        have e : (fun j : Fin d => patch y i.succ c j.succ) =
            patch (fun j : Fin d => y j.succ) i c := by
          funext j
          simp [patch]
        have p0 : patch y i.succ c 0 = y 0 := if_neg (Fin.succ_ne_zero i).symm
        simp only [dot]
        rw [e, ih, p0]
        grind
  constructor
  · intro h y
    have e : (fun _ : Fin n => x o) = x := funext fun j => (h j).symm
    unfold eqn
    rw [e]
    have g : (fun j => x (l j) - x (r j)) = fun _ => 0 := by
      funext j
      rw [h (l j), h (r j)]
      grind
    rw [g, dz]
    grind
  intro h
  have bad : ¬ ∀ i, x (l i) = x (r i) := fun he => h (connected x he)
  obtain ⟨i,hi⟩ := not_forall.mp bad
  let a := fun j => x (l j) - x (r j)
  let b := F (fun _ => x o) - F x
  have ha : a i ≠ 0 := by unfold a; grind
  refine ⟨i, fun y => patch y i ((a i)⁻¹ * (b - dot a y)), ?_, ?_⟩
  · intro y hy
    constructor
    · change dot a (patch y i _) = b
      rw [dp, hy]
      grind
    · funext j
      simp only [patch]
      grind
  · intro y hy
    change dot a y = b at hy
    refine ⟨by simp [patch], ?_⟩
    funext j
    show patch (patch y i 0) i ((a i)⁻¹ * (b - dot a (patch y i 0))) j = y j
    rw [dp, hy]
    simp only [patch]
    grind
