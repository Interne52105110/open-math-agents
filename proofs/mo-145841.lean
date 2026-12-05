import OMAStatements.S_mo_145841
import Mathlib

/-!
For the identity map the Birkhoff averages are constant (for n not zero), so the level set of an
observable is just its fibre. Take f the identity of the real line, and g a bijection from the
plane onto the line sending the open half-plane x.1 > 0 onto the positive reals (built from
cardinality equalities). All fibres are singletons, the positive-level unions are the positive
half-line and the open half-plane, of dimensions 1 and 2.
-/

theorem OMA.solution : type_of% @OMA.S_mo_145841.main := by
  have hlev : ∀ (X : Type) (φ : X → ℝ) (a : ℝ), OMA.S_mo_145841.level id φ a = {x | φ x = a} := by
    intro X φ a
    ext x
    show Filter.Tendsto (fun n : ℕ => birkhoffAverage ℝ id φ n x) Filter.atTop (nhds a) ↔ φ x = a
    constructor
    · intro h
      exact tendsto_nhds_unique ((Function.isFixedPt_id x).tendsto_birkhoffAverage ℝ φ) h
    · intro h
      rw [← h]
      exact (Function.isFixedPt_id x).tendsto_birkhoffAverage ℝ φ
  have hU : ∀ (X : Type) (φ : X → ℝ),
      (⋃ (a : ℝ) (_ : 0 < a), OMA.S_mo_145841.level id φ a) = {x | 0 < φ x} := by
    intro X φ
    ext x
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨a, ha, hx⟩
      rw [hlev] at hx
      show 0 < φ x
      rw [show φ x = a from hx]
      exact ha
    · intro hx
      refine ⟨φ x, hx, ?_⟩
      rw [hlev]
      exact show φ x = φ x from rfl
  obtain ⟨S, hSdef⟩ : ∃ S : Set (ℝ × ℝ), S = {x | 0 < x.1} := ⟨_, rfl⟩
  have hmem : ∀ x, x ∈ S ↔ 0 < x.1 := by
    intro x
    subst hSdef
    exact Iff.rfl
  have hSopen : IsOpen S := by
    rw [hSdef]
    exact isOpen_lt continuous_const continuous_fst
  have hP : Cardinal.mk (ℝ × ℝ) = Cardinal.continuum := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_real, Cardinal.continuum_mul_self]
  have h1 : Cardinal.mk S = Cardinal.mk (Set.Ioi (0:ℝ)) := by
    rw [Cardinal.mk_Ioi_real]
    apply le_antisymm
    · rw [← hP]
      exact Cardinal.mk_set_le S
    · rw [← Cardinal.mk_Ioi_real 0]
      exact Cardinal.mk_le_of_injective
        (f := fun t : Set.Ioi (0:ℝ) => (⟨(t.1, 0), (hmem _).2 t.2⟩ : S))
        (fun a b hab => Subtype.ext (congrArg (fun z : S => z.1.1) hab))
  have h2 : Cardinal.mk (Sᶜ : Set (ℝ × ℝ)) = Cardinal.mk (Set.Iic (0:ℝ)) := by
    rw [Cardinal.mk_Iic_real]
    apply le_antisymm
    · rw [← hP]
      exact Cardinal.mk_set_le Sᶜ
    · rw [← Cardinal.mk_Iic_real 0]
      exact Cardinal.mk_le_of_injective
        (f := fun t : Set.Iic (0:ℝ) =>
          (⟨(t.1, 0), fun h => (not_lt.mpr t.2) ((hmem _).1 h)⟩ : (Sᶜ : Set (ℝ × ℝ))))
        (fun a b hab => Subtype.ext (congrArg (fun z : (Sᶜ : Set (ℝ × ℝ)) => z.1.1) hab))
  obtain ⟨e1⟩ := Cardinal.eq.mp h1
  obtain ⟨e2⟩ := Cardinal.eq.mp h2
  have hg : ∃ g : ℝ × ℝ → ℝ, (∀ x, 0 < g x ↔ x ∈ S) ∧ Function.Bijective g := by
    classical
    refine ⟨fun x => if h : x ∈ S then (e1 ⟨x, h⟩ : ℝ) else (e2 ⟨x, Set.mem_compl h⟩ : ℝ),
      ?_, ?_, ?_⟩
    · intro x
      dsimp only
      by_cases h : x ∈ S
      · rw [dif_pos h]
        exact ⟨fun _ => h, fun _ => (e1 ⟨x, h⟩).2⟩
      · rw [dif_neg h]
        have h2' : ((e2 ⟨x, Set.mem_compl h⟩ : ℝ)) ≤ 0 := (e2 ⟨x, Set.mem_compl h⟩).2
        exact ⟨fun hp => absurd hp (not_lt.mpr h2'), fun hx => absurd hx h⟩
    · intro x y hxy
      dsimp only at hxy
      by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
      · rw [dif_pos hx, dif_pos hy] at hxy
        have := e1.injective (Subtype.ext hxy)
        exact congrArg Subtype.val this
      · rw [dif_pos hx, dif_neg hy] at hxy
        have ha : 0 < ((e1 ⟨x, hx⟩ : ℝ)) := (e1 ⟨x, hx⟩).2
        have hb : ((e2 ⟨y, Set.mem_compl hy⟩ : ℝ)) ≤ 0 := (e2 ⟨y, Set.mem_compl hy⟩).2
        linarith
      · rw [dif_neg hx, dif_pos hy] at hxy
        have ha : 0 < ((e1 ⟨y, hy⟩ : ℝ)) := (e1 ⟨y, hy⟩).2
        have hb : ((e2 ⟨x, Set.mem_compl hx⟩ : ℝ)) ≤ 0 := (e2 ⟨x, Set.mem_compl hx⟩).2
        linarith
      · rw [dif_neg hx, dif_neg hy] at hxy
        have := e2.injective (Subtype.ext hxy)
        exact congrArg Subtype.val this
    · intro a
      by_cases ha : 0 < a
      · refine ⟨(e1.symm ⟨a, ha⟩).1, ?_⟩
        dsimp only
        rw [dif_pos (e1.symm ⟨a, ha⟩).2]
        simp
      · have ha' : a ≤ 0 := not_lt.mp ha
        refine ⟨(e2.symm ⟨a, ha'⟩).1, ?_⟩
        dsimp only
        rw [dif_neg (show (e2.symm ⟨a, ha'⟩).1 ∉ S from (e2.symm ⟨a, ha'⟩).2)]
        simp
  obtain ⟨g, hgpos, hginj, hgsurj⟩ := hg
  refine ⟨fun x => x, g, fun a => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hlev]
    exact dimH_subsingleton (fun x hx y hy => (show x = a from hx).trans (show y = a from hy).symm)
  · rw [hlev]
    exact dimH_subsingleton
      (fun x hx y hy => hginj ((show g x = a from hx).trans (show g y = a from hy).symm))
  · rw [hlev, hlev]
    obtain ⟨x, hx⟩ := hgsurj a
    exact ⟨fun _ => ⟨x, show g x = a from hx⟩, fun _ => ⟨a, show (fun x : ℝ => x) a = a from rfl⟩⟩
  · rw [hU, Real.dimH_of_nonempty_interior]
    · simp
    · rw [IsOpen.interior_eq (isOpen_lt continuous_const continuous_id')]
      exact ⟨1, show (0:ℝ) < 1 from one_pos⟩
  · have hgS : {x | 0 < g x} = S := Set.ext hgpos
    rw [hU, hgS, Real.dimH_of_nonempty_interior]
    · rw [Module.finrank_prod, Module.finrank_self]
      norm_num
    · rw [IsOpen.interior_eq hSopen]
      exact ⟨(1, 0), (hmem _).2 one_pos⟩
