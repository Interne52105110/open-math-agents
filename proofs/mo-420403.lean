import OMAStatements.S_mo_420403
import Mathlib

/-!
Associativity gives the cocycle identity. On the full index set every such
cocycle is a coboundary by fixing the last argument. Twist by these primitives.
-/

open OMA.S_mo_420403 in
theorem OMA.solution : type_of% @OMA.S_mo_420403.main := by
  intro I Z G H _ _ _ a b g h A B ha hb hg hh
  have coc {K : Type} [Group K] (u : Z → K) (f : I → I → K) (D : I → I → I → Z)
      (hu : IsCentralKernel u) (hf : HasLiftingObstruction u f D) (i j k l : I) :
      cechDiff2 D i j k l = 0 := by
    have e : D j k l + D i j l = D i j k + D i k l := by
      apply hu.2.1
      rw [hu.1, hu.1]
      suffices u (D j k l) * u (D i j l) * f i l =
          u (D i j k) * u (D i k l) * f i l from mul_right_cancel this
      calc
        _ = f i j * (f j k * f k l) := by
          rw [hf j k l, ← mul_assoc (f i j), ← hu.2.2 (D j k l) (f i j), mul_assoc, mul_assoc, hf i j l]
        _ = _ := by rw [← mul_assoc, hf i j k, mul_assoc, hf i k l, mul_assoc]
    unfold cechDiff2
    rw [show D j k l = D i j k + D i k l - D i j l from eq_sub_of_add_eq e]
    abel
  have ca := coc a g A ha hg
  have cb := coc b h B hb hh
  have twist (c : I → I → Z) : HasLiftingObstruction a (fun i j => a (c i j) * g i j)
      (fun i j k => A i j k + cechDiff1 c i j k) := by
    intro i j k
    rw [mul_assoc, ← mul_assoc (g i j), ← ha.2.2 (c j k), mul_assoc (a (c j k)), hg,
      ← mul_assoc, ← mul_assoc, ← mul_assoc, ← ha.1, ← ha.1, ← ha.1]
    apply congrArg (fun z => a z * g i k)
    simp only [cechDiff1, sub_eq_add_neg]
    abel
  have primitive (D : I → I → I → Z) (hd : ∀ i j k l, cechDiff2 D i j k l = 0) :
      ∃ c : I → I → Z, ∀ i j k, D i j k = cechDiff1 c i j k := by
    by_cases hn : Nonempty I
    · obtain ⟨l⟩ := hn
      refine ⟨fun i j => D i j l, fun i j k => ?_⟩
      exact (sub_eq_zero.mp (hd i j k l)).symm
    · exact ⟨fun _ _ => 0, fun i => (hn ⟨i⟩).elim⟩
  obtain ⟨c, hc⟩ := primitive A ca
  obtain ⟨d, hd⟩ := primitive B cb
  have diff (i j k : I) : A i j k - B i j k = cechDiff1 (fun x y => c x y - d x y) i j k := by
    rw [hc, hd]
    simp only [cechDiff1, sub_eq_add_neg]
    abel
  refine ⟨⟨ca, cb, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro t i j k l
    unfold cechDiff2 cechDiff1
    abel
  · intro t
    exact ⟨twist t, t, fun i j k => add_sub_cancel_left _ _⟩
  · exact ⟨fun _ _ => 0, by simp [cechDiff1]⟩
  · intro _
    refine ⟨fun i j => d i j - c i j, fun i j k => ?_⟩
    rw [hc, hd]
    simp only [cechDiff1, sub_eq_add_neg]
    abel
  · rintro D _ ⟨t, ht⟩
    refine ⟨fun i j => (c i j - d i j) + t i j, fun i j k => ?_⟩
    rw [← sub_add_sub_cancel (A i j k) (B i j k) (D i j k), diff, ht]
    simp only [cechDiff1, sub_eq_add_neg]
    abel
  · intro two
    refine iff_of_true ⟨fun i j => c i j - d i j, ?_⟩ ⟨fun x y => c x y - d x y, diff⟩
    intro i j k
    refine ⟨B i j k, ?_, hh i j k⟩
    rw [twist (fun x y => c x y - d x y) i j k]
    dsimp only
    rw [← diff, ← add_sub_assoc, two, ← two (B i j k), add_sub_cancel_right]
  · intro two
    refine iff_of_true ⟨c, ?_⟩ ⟨c, fun i j k => by rw [sub_zero, hc]⟩
    intro i j k
    have az : a 0 = 1 := by
      have e := ha.1 0 0
      rw [zero_add] at e
      exact mul_left_cancel (show a 0 * a 0 = a 0 * 1 by rw [mul_one, ← e])
    rw [twist c i j k]
    dsimp only
    rw [← hc, two, az, one_mul]
