import OMAStatements.S_mo_45421
import Mathlib

/-!
Use an indiscrete two point space with a skyscraper ring of order six.
The cokernel of doubling on one free generator is killed by two but
maps nontrivially to the unit via tripling. Every cover contains the
whole space, where a nonempty free basis would contradict doubling.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace in
open SheafOfModules OMA.S_mo_45421 in
theorem OMA.solution : type_of% @OMA.S_mo_45421.main := by
  classical
  have free_case {C : Type 1} [Category.{0} C] [Preadditive C]
      (L N : C) (I : Type) [HasCoproduct (fun _ : I => L)]
      (e : (∐ fun _ : I => L) ⟶ N) (he : IsIso e) (h : 𝟙 N + 𝟙 N = 0) :
      𝟙 L + 𝟙 L = 0 ∨ 𝟙 N = 0 := by
    by_cases hn : Nonempty I
    · left
      obtain ⟨j⟩ := hn
      let u := Sigma.ι (fun _ : I => L) j ≫ e
      let v := inv e ≫ Sigma.desc (fun _ : I => 𝟙 L)
      have huv : u ≫ v = 𝟙 L := by
        unfold u v
        rw [Category.assoc, IsIso.hom_inv_id_assoc, Sigma.ι_desc]
      simpa only [Preadditive.add_comp, Preadditive.comp_add, Category.id_comp,
        huv, zero_comp, comp_zero] using congrArg (fun k : N ⟶ N => u ≫ k ≫ v) h
    · right
      apply (cancel_epi e).mp
      apply Sigma.hom_ext
      intro j
      exact (hn ⟨j⟩).elim
  let _ : TopologicalSpace Bool := ⊤
  let B := TopCat.of Bool
  have : IndiscreteTopology B := ⟨rfl⟩
  let p : B := true
  let A := skyscraperSheaf p (CommRingCat.of (ZMod 6))
  let X : SheafedSpace CommRingCat.{0} := ⟨⟨B, A.obj⟩, A.property⟩
  refine ⟨X, ?_, ?_⟩
  · intro S
    constructor
    intro e
    let h : B ≃ₜ S := TopCat.homeoOfIso ((SheafedSpace.forget CommRingCat).mapIso e)
    have : T0Space B := h.symm.t0Space
    let q : B := false
    have eq : Inseparable p q := by
      apply inseparable_iff_forall_isOpen.mpr
      intro U hu
      rcases (IndiscreteTopology.isOpen_iff U).mp hu with rfl | rfl <;> simp
    exact (by decide : true ≠ false) eq.eq
  let R := ringCatSheaf X
  have ev (V : (Opens B)ᵒᵖ) : A.obj.obj V =
      if p ∈ V.unop then CommRingCat.of (ZMod 6) else terminal CommRingCat := rfl
  have evtop : A.obj.obj (op ⊤) = CommRingCat.of (ZMod 6) :=
    (ev _).trans (if_pos (Opens.mem_top p))
  have two : (1 : R.obj.obj (op ⊤)) + 1 ≠ 0 := by
    change (1 : A.obj.obj (op ⊤)) + 1 ≠ 0
    rw [evtop]
    exact (by decide : (1 : ZMod 6) + 1 ≠ 0)
  have three : (1 : R.obj.obj (op ⊤)) + 1 + 1 ≠ 0 := by
    change (1 : A.obj.obj (op ⊤)) + 1 + 1 ≠ 0
    rw [evtop]
    exact (by decide : (1 : ZMod 6) + 1 + 1 ≠ 0)
  let L := SheafOfModules.unit R
  let t : L ⟶ L := 𝟙 L + 𝟙 L + 𝟙 L
  have ht : t ≠ 0 := fun h => three (congrArg
    (fun f : L ⟶ L => f.val.app (op ⊤) (1 : R.obj.obj (op ⊤))) h)
  have h6 : t + t = 0 := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    change ∀ y : A.obj.obj V, y + y + y + (y + y + y) = 0
    rw [ev V]
    by_cases h : p ∈ V.unop
    · rw [if_pos h]
      exact (by decide : ∀ y : ZMod 6, y + y + y + (y + y + y) = 0)
    · rw [if_neg h]
      have := CommRingCat.subsingleton_of_isTerminal (terminalIsTerminal (C := CommRingCat.{0}))
      intro y
      exact Subsingleton.elim _ _
  let F := free (R := R) Unit
  let f : F ⟶ F := 𝟙 F + 𝟙 F
  let M := cokernel f
  have nz : ¬ IsZero M := by
    intro hz
    let g : F ⟶ L := Sigma.desc (fun _ : Unit => t)
    have fg : f ≫ g = 0 := by
      apply Sigma.hom_ext
      intro i
      change ιFree i ≫ (𝟙 F + 𝟙 F) ≫ g = ιFree i ≫ (0 : F ⟶ L)
      have e : ιFree i ≫ g = t := Sigma.ι_desc (fun _ : Unit => t) i
      rw [Preadditive.add_comp, Category.id_comp, Preadditive.comp_add, e, h6, comp_zero]
    have hg : g = 0 := by
      rw [← cokernel.π_desc f g fg, hz.eq_of_src (cokernel.desc f g fg) 0, comp_zero]
    apply ht
    have e : ιFree () ≫ g = t := Sigma.ι_desc (fun _ : Unit => t) ()
    rw [← e, hg, comp_zero]
  refine ⟨M, (presentationOfIsCokernelFree f (cokernel.π f)
    (cokernel.condition f) (cokernelIsCokernel f)).isQuasicoherent, nz, ?_⟩
  intro hl
  obtain ⟨q, hq⟩ := hl.exists_isLocallyFreeData
  obtain ⟨V, a, ha, hp⟩ := q.coversTop ⊤ p (Opens.mem_top p)
  obtain ⟨i, ⟨b⟩⟩ := (Sieve.mem_ofObjects_iff ..).mp ha
  have hi : ⊤ ≤ q.X i := by
    have hi' : p ∈ q.X i := b.le hp
    rcases (IndiscreteTopology.isOpen_iff (q.X i : Set B)).mp (q.X i).2 with h | h
    · change p ∈ (q.X i : Set B) at hi'
      rw [h] at hi'
      exact False.elim hi'
    · intro x _
      change x ∈ (q.X i : Set B)
      rw [h]
      exact Set.mem_univ x
  have hM : 𝟙 M + 𝟙 M = 0 := by
    apply (cancel_epi (cokernel.π f)).mp
    rw [Preadditive.comp_add, Category.comp_id, comp_zero]
    have hc := cokernel.condition f
    change (𝟙 F + 𝟙 F) ≫ cokernel.π f = 0 at hc
    rw [Preadditive.add_comp, Category.id_comp] at hc
    exact hc
  let N := M.over (q.X i)
  have hN : 𝟙 N + 𝟙 N = 0 := congrArg (fun k : M ⟶ M => k.over (q.X i)) hM
  let σ := q.generators i
  have hσ : IsIso σ.π := hq.isIso i
  let L' := SheafOfModules.unit (R.over (q.X i))
  rcases free_case L' N σ.I σ.π hσ hN with e | e
  · exact two (congrArg (fun k : L' ⟶ L' =>
      k.val.app (op (Over.mk (homOfLE hi))) (1 : R.obj.obj (op ⊤))) e)
  · apply nz
    rw [IsZero.iff_id_eq_zero]
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro W
    exact congrArg (fun k : N ⟶ N =>
      k.val.app (op (Over.mk (homOfLE (le_top.trans hi : W.unop ≤ q.X i))))) e
