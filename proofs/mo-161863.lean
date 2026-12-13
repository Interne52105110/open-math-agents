import OMAStatements.S_mo_161863
import Mathlib

/-!
The operator norm bound preserves both boundedness and convergence to zero.
Descend the coordinate map and characterize its range by fixed representatives.
-/

open OMA.S_mo_161863 in
theorem OMA.solution : type_of% @OMA.S_mo_161863.main := by
  intro X _ _ U P hp
  let F : boundedSeq X →ₗ[ℝ] boundedSeq X :=
    { toFun := fun x => ⟨fun n => P (x.val n), by
        obtain ⟨c, hc⟩ := x.property
        exact ⟨‖P‖ * c, fun n => (P.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hc n) (norm_nonneg P))⟩⟩
      map_add' := fun x y => Subtype.ext (funext fun n => map_add P (x.val n) (y.val n))
      map_smul' := fun r x => Subtype.ext (funext fun n => map_smul P r (x.val n)) }
  let N := nullSeq X U
  have hn : N ≤ N.comap F := by
    intro x hx
    change Filter.Tendsto (fun n => ‖x.val n‖) U (nhds 0) at hx
    change Filter.Tendsto (fun n => ‖P (x.val n)‖) U (nhds 0)
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => P.le_opNorm (x.val n))
      (by simpa using hx.const_mul ‖P‖)
  have pp (x : X) : P (P x) = P x := DFunLike.congr_fun hp x
  let Q := N.mapQ N F hn
  refine ⟨Q, fun x => ⟨F x, fun _ => rfl, rfl⟩, ?_, ?_⟩
  · apply LinearMap.ext
    intro q
    obtain ⟨x, rfl⟩ := N.mkQ_surjective q
    have h : F (F x) = F x := Subtype.ext (funext fun n => pp (x.val n))
    exact congrArg N.mkQ h
  · intro q
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨x, rfl⟩ := N.mkQ_surjective a
      exact ⟨F x, fun n => ⟨x.val n, rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have h : F x = x := by
        apply Subtype.ext
        funext n
        change P (x.val n) = x.val n
        obtain ⟨y, hy⟩ := hx n
        change P y = x.val n at hy
        rw [← hy, pp]
      exact ⟨N.mkQ x, congrArg N.mkQ h⟩
