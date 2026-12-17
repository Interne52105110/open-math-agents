import OMAStatements.S_mo_206807
import Mathlib

/-!
A decider reduces to any language with fixed yes and no instances.
Pad each word by the square of a polynomial witness bound, checking the
padding in the verifier. Short inputs inject into fixed-length binary words.
-/

open OMA.S_mo_206807 in
theorem OMA.solution : type_of% @OMA.S_mo_206807.main := by
  constructor
  · rintro A ha ⟨x,hx⟩ ⟨y,hy⟩ h
    by_contra hn
    apply h
    refine ⟨ha, ?_⟩
    intro L hl
    have hp : P L := by
      by_contra hc
      exact hn ⟨L,hl,hc⟩
    obtain ⟨f,hf,he⟩ := hp
    refine ⟨fun z => if f z = [true] then x else y,
      FP.branch hf (FP.const _) (FP.const _) (FP.const _), ?_⟩
    intro z
    rw [he]
    by_cases hz : f z = [true] <;> simp [hz,hx,hy]
  · rintro A ⟨⟨v,⟨hv,he⟩,d,hd⟩,hard⟩
    let enc (m : ℕ) (x : W) := List.replicate m false ++ true :: x
    have dec (m : ℕ) (x : W) : strip (enc m x) = x := by
      induction m with
      | zero => rfl
      | succ m ih => unfold enc; rw [List.replicate_succ]; exact ih
    let pad (x : W) := enc ((x.length+2)^((d+1)*2)) x
    have unpad (x : W) : strip (pad x) = x := dec _ _
    have big (x : W) : (x.length+2)^(d+1) ≤ (pad x).length.sqrt := by
      apply Nat.le_sqrt'.mpr
      simp only [pad, enc, List.length_append, List.length_replicate, pow_mul]
      exact Nat.le_add_right _ _
    have large (x : W) : x.length+2 ≤ (x.length+2)^(d+1) := by
      simpa using Nat.pow_le_pow_right (show 0 < x.length+2 by omega) (show 1 ≤ d+1 by omega)
    have poly : Poly pad :=
      FP.seq FP.append (FP.zeros ((d+1)*2)) (FP.seq FP.append (FP.const [true]) FP.fst)
    let B : Lang := fun x => pad (strip x) = x ∧ A (strip x)
    have red (x : W) : A x ↔ B (pad x) := by simp [B,unpad]
    let r : Op := fun x w => if pad (strip x) = x then v (strip x) w else []
    have vr : Verifies B r := by
      refine ⟨FP.branch (FP.seq (f := fun x _ => pad x) (g := fun x _ => strip x) (h := fun _ y => y) poly FP.skip FP.snd) FP.fst
        (FP.seq hv FP.skip FP.snd) (FP.const []), ?_⟩
      intro x
      by_cases h : pad (strip x) = x <;> simp [r,B,h,he]
    have br (x w : W) (h : r x w = [true]) : w.length ≤ x.length.sqrt := by
      unfold r at h
      split at h
      next eq =>
        exact (hd _ _ h).trans ((Nat.pow_le_pow_right (show 0 < (strip x).length+2 by omega) (Nat.le_succ d)).trans
          (by simpa only [eq] using big (strip x)))
      next => contradiction
    refine ⟨B, ⟨⟨r,vr,1,fun x w h => (br x w h).trans ?_⟩, ?_⟩,
      ⟨pad,poly,red⟩, ?_, ⟨r,vr,br⟩⟩
    · rw [pow_one]
      exact (Nat.sqrt_le_self _).trans (Nat.le_add_right _ _)
    · intro L hl
      obtain ⟨g,hg,eg⟩ := hard L hl
      exact ⟨fun x => pad (g x), FP.seq (f := fun x _ => pad x) (g := fun x _ => g x) (h := fun _ y => y) poly hg FP.snd, fun x => (eg x).trans (red _)⟩
    · intro n S hs
      have eq (x : ↥S) : pad (strip x.val) = x.val := (hs _ x.property).1.1
      have short (x : ↥S) : (strip x.val).length ≤ n.sqrt := by
        have h := (large (strip x.val)).trans (big (strip x.val))
        rw [eq x] at h
        exact (Nat.le_add_right _ 2).trans (h.trans (Nat.sqrt_le_sqrt (hs _ x.property).2))
      let j : ↥S → List.Vector Bool (n.sqrt + 1) := fun x =>
        ⟨enc (n.sqrt - (strip x.val).length) (strip x.val), by
          simp only [enc,List.length_append,List.length_replicate,List.length_cons]
          have := short x
          omega⟩
      have recover (x : ↥S) : pad (strip (j x).val) = x.val := by
        change pad (strip (enc _ _)) = _
        rw [dec,eq]
      have inj : Function.Injective j := by
        intro x y h
        exact Subtype.ext ((recover x).symm.trans (by rw [h,recover]))
      simpa [card_vector] using Fintype.card_le_of_injective j inj

