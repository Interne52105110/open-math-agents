import OMAStatements.S_mo_231743
import Mathlib

/-!
A vector zero at one coordinate has output zero there by invariance.
On constant inputs permutations identify every output coordinate, and the
resulting endomorphism commutes with the action.
-/

theorem OMA.solution : type_of% @OMA.S_mo_231743.main := by
  intro k V G _ _ _ _ ρ h1 hs hz m T he hp
  cases isEmpty_or_nonempty (Fin m) with
  | inl h =>
    exact ⟨0, LinearMap.ext fun _ => funext fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨i⟩ := h
    let D : V →ₗ[k] V :=
      { toFun := fun v => T (fun _ => v) i
        map_add' := by
          intro v w
          change T ((fun _ => v) + (fun _ => w)) i = _
          rw [map_add, Pi.add_apply]
        map_smul' := by
          intro c v
          change T (c • (fun _ => v)) i = _
          rw [map_smul, Pi.smul_apply, RingHom.id_apply] }
    obtain ⟨c, hc⟩ := hs D (by
      intro g
      apply LinearMap.ext
      intro v
      exact he (fun _ => g) (fun _ => v) i)
    refine ⟨c, ?_⟩
    apply LinearMap.ext
    intro x
    funext j
    let y : Fin m → V := fun _ => x j
    have hzero : T (x - y) j = 0 := by
      apply hz
      intro g
      let a : Fin m → G := fun l => if l = j then g else 1
      have ha : (fun l => ρ (a l) ((x - y) l)) = x - y := by
        funext l
        by_cases hl : l = j
        · subst l
          simp [y]
        · simp [a, hl, h1]
      have e := he a (x - y) j
      rw [ha, show a j = g by simp [a]] at e
      exact e.symm
    rw [map_sub, Pi.sub_apply, sub_eq_zero] at hzero
    have e : D (x j) = T y j := by
      have hsij := hp (Equiv.swap i j) y i
      rw [Equiv.swap_apply_left] at hsij
      exact hsij
    rw [hzero, ← e, hc]
    rfl
