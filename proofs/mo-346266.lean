import OMAStatements.S_mo_346266
import Mathlib

/-!
On a single vertex without arrows every extension functional vanishes.
Uniqueness forces the last inverse translate to have zero identity map.
-/

open OMA.S_mo_346266 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_346266.main) := by
  intro h
  let q : QuiverData 1 := fun _ _ => 0
  have ha : Acyclic q := by
    intro i hi
    cases hi with
    | single e => exact Nat.lt_irrefl 0 e
    | tail _ e => exact Nat.lt_irrefl 0 e
  let X : Rep ℚ q := ⟨fun _ => 1, fun _ => 0⟩
  let O : Rep ℚ q := ⟨fun _ => 0, fun _ => 0⟩
  have hz (U V : Rep ℚ q) (e : ArrowMaps U V) : e = 0 := by
    funext i j a
    exact Fin.elim0 a
  have hp : Preprojective X := by
    refine ⟨1, O, ⟨X, rfl, ?_⟩, fun _ => inferInstanceAs (Subsingleton (Fin 0 → ℚ))⟩
    refine ⟨⟨0, fun _ => rfl⟩, ?_⟩
    intro Z l
    refine ⟨⟨fun _ => 0, fun a => Fin.elim0 a⟩, ?_, ?_⟩
    · intro e
      rw [hz X Z e, map_zero]
      rfl
    · rintro ⟨v, hv⟩ _
      have he : v = fun _ => 0 := by
        funext i
        ext x j
        exact Fin.elim0 j
      subst v
      rfl
  obtain ⟨s, P, Y, hs, _, ht, f, hf⟩ := h ℚ 1 q ha X hp 1
  cases s with
  | zero => omega
  | succ s =>
    obtain ⟨Z, _, l, hl⟩ := ht
    let a : Hom Y Y := ⟨fun _ => LinearMap.id, fun i => Fin.elim0 i⟩
    let b : Hom Y Y := ⟨fun _ => 0, fun i => Fin.elim0 i⟩
    have hab : a = b := by
      apply (hl Y ⟨0, fun _ => rfl⟩).unique
      · intro e
        exact (congrArg l.val (hz Y Z _)).trans (map_zero l.val)
      · intro e
        exact (congrArg l.val (hz Y Z _)).trans (map_zero l.val)
    have he := congrArg (fun u : Hom Y Y => u.vertex 0 (f.vertex 0 1)) hab
    change f.vertex 0 1 = 0 at he
    exact one_ne_zero (hf 0 (he.trans (map_zero _).symm))
