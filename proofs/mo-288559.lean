import OMAStatements.S_mo_288559
import Mathlib

/-!
Commuting multiples with character maps gives descent and injectivity gives uniqueness.
Check the two cyclic character groups directly, then iterate descent for sections.
-/

open OMA.S_mo_288559 in
theorem OMA.solution : type_of% @OMA.S_mo_288559.main := by
  have addN (G : AbGroup) (N) (a b) :
      G.add (nsmul G N a) (nsmul G N b) = nsmul G N (G.add a b) := by
    induction N with
    | zero => exact G.zero_add _
    | succ n ih =>
      simp only [nsmul]
      rw [← ih, G.add_assoc, G.add_assoc,
        ← G.add_assoc (nsmul G n a), G.add_comm (nsmul G n a), G.add_assoc]
  have mapN {G H : AbGroup} (f : AbHom G H) (n) (x) :
      f.toFun (nsmul G n x) = nsmul H n (f.toFun x) := by
    induction n with
    | zero => exact f.map_zero
    | succ n ih => simp only [nsmul, f.map_add, ih]
  have liftN (C : CoarseModuliPic) (N) (h : HasUniformStabBound C N) (L) :
      ∃ x, C.pullback.toFun x = nsmul C.PicStack N L := by
    apply (C.descent_iff _).mpr
    intro p
    rw [mapN]
    exact h.2 p _
  have rat (C : CoarseModuliPic) (N) (h : HasUniformStabBound C N) :
      IsRationalIso C.pullback := by
    refine ⟨?_, fun b => ⟨N, h.1, liftN C N h b⟩⟩
    intro a ha
    have e := C.pullback_injective a _ (ha.trans C.pullback.map_zero.symm)
    exact ⟨1, by decide, by rw [e, nsmul, nsmul, C.PicM.zero_add]⟩
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro C N h L
    obtain ⟨x,hx⟩ := liftN C N h L
    exact ⟨x,hx,fun y hy => C.pullback_injective _ _ (hy.trans hx.symm)⟩
  · intro C N h
    refine ⟨rat C N h, ?_⟩
    intro x y a b hx hy
    rw [C.pullback.map_add, hx, hy]
    exact addN _ _ _ _
  · intro k hk hk' h
    obtain ⟨x,hx⟩ := h
    have e : 0 = (show Fin 12 from nsmul m11Pic.PicStack k hodgeClassM11).val :=
      congrArg (fun z : Fin 12 => z.val) hx
    interval_cases k <;> exact absurd e (by decide +kernel)
  · exact ⟨PUnit.unit, rfl⟩
  · apply rat m11Pic 12
    refine ⟨by decide, ?_⟩
    intro b
    change Bool at b
    cases b
    · change ∀ x : Fin 6, nsmul (cyclicAbGroup 6 (by decide)) 12 x = (0 : Fin 6)
      intro x
      fin_cases x <;> rfl
    · change ∀ x : Fin 4, nsmul (cyclicAbGroup 4 (by decide)) 12 x = (0 : Fin 4)
      intro x
      fin_cases x <;> rfl
  · intro C S N x L hx k
    have plus (m n) : nsmul C.PicStack (m+n) L =
        C.PicStack.add (nsmul C.PicStack m L) (nsmul C.PicStack n L) := by
      induction m with
      | zero => simp only [Nat.zero_add, nsmul, C.PicStack.zero_add]
      | succ m ih => simp only [Nat.succ_add, nsmul, ih, C.PicStack.add_assoc]
    have e : C.pullback.toFun (nsmul C.PicM k x) = nsmul C.PicStack (k*N) L := by
      rw [mapN, hx]
      induction k with
      | zero => simp only [Nat.zero_mul, nsmul]
      | succ k ih => rw [nsmul, ih, Nat.succ_mul, plus, C.PicStack.add_comm]
    refine ⟨e, ?_⟩
    rw [← e]
    exact ⟨S.secPullback _⟩
