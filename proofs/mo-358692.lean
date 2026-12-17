import OMAStatements.S_mo_358692
import Mathlib

/-!
Give a three-point space a generic point in every nonempty open.
Over this point allow a real coordinate to vary freely, and prescribe
different values at the other two points. Local sections interpolate
on their overlap, but a global real coordinate would have to be constant.
-/

open OMA.S_mo_358692 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358692.main) := by
  intro H
  let Y := Option Bool
  let _ : TopologicalSpace Y := {
    IsOpen := fun s => ∀ y ∈ s, none ∈ s
    isOpen_univ := fun _ _ => trivial
    isOpen_inter := fun _ _ h k y hy => ⟨h y hy.1, k y hy.2⟩
    isOpen_sUnion := by
      rintro S h y ⟨s,hs,hy⟩
      exact ⟨s,hs,h s hs y hy⟩ }
  let d : Bool → ℝ := fun b => if b then 1 else 0
  let X := {p : Y × ℝ // ∀ b, p.1 = some b → p.2 = d b}
  let f : C(X,Y) := ⟨fun x => x.val.1, continuous_fst.comp continuous_subtype_val⟩
  let U : TopologicalSpace.Opens Y := ⊤
  let V : Cover U Bool := {
    opens := fun i => ⟨{y | y = none ∨ y = some i}, fun _ _ => Or.inl rfl⟩
    le := fun _ => le_top
    covers := by
      intro y _
      cases y with
      | none => exact ⟨false, Or.inl rfl⟩
      | some b => exact ⟨b, Or.inr rfl⟩ }
  let s : ∀ i, Section f (V.opens i) := fun i => {
    map := ⟨fun y => ⟨(y.val, d i), by
      intro b hb
      change y.val = some b at hb
      have hy : y.val = none ∨ y.val = some i := y.property
      rw [hb] at hy
      exact congrArg d (Option.some.inj (hy.resolve_left (by simp))).symm⟩,
      by apply Continuous.subtype_mk; exact continuous_subtype_val.prodMk continuous_const⟩
    projects := fun _ => rfl }
  have g (i j : Bool) (h : i < j) :
      Arrow ((s i).restrict (inf_le_left : V.opens i ⊓ V.opens j ≤ V.opens i))
        ((s j).restrict inf_le_right) := by
    refine {
      toFun := fun p => ⟨(p.2.val, (1 - (p.1.val : ℝ)) * d i + p.1.val * d j), ?_⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_
      prop' := fun _ _ => rfl }
    · intro b hb
      change p.2.val = some b at hb
      have hy : (p.2.val = none ∨ p.2.val = some i) ∧
          (p.2.val = none ∨ p.2.val = some j) := p.2.property
      simp [hb] at hy
      exact (h.ne (Option.some.inj (hy.1.symm.trans hy.2))).elim
    · apply Continuous.subtype_mk
      fun_prop
    · intro x
      apply Subtype.ext
      change (x.val, (1 - ((0 : unitInterval) : ℝ)) * d i +
        ((0 : unitInterval) : ℝ) * d j) = (x.val, d i)
      simp
    · intro x
      apply Subtype.ext
      change (x.val, (1 - ((1 : unitInterval) : ℝ)) * d i +
        ((1 : unitInterval) : ℝ) * d j) = (x.val, d j)
      simp
  obtain ⟨t, _⟩ := (H X Y f U Bool V).1 s g (by
    intro i j k hij hjk
    have no : ¬ ∃ a b c : Bool, a < b ∧ b < c := by decide
    exact (no ⟨i,j,k,hij,hjk⟩).elim)
  let r : Y → ℝ := fun y => (t.map ⟨y,trivial⟩).val.2
  have cr : Continuous r := continuous_snd.comp (continuous_subtype_val.comp
    (t.map.continuous.comp (continuous_id.subtype_mk (fun y : Y => show y ∈ U from trivial))))
  have eq (b : Bool) : r none = d b := by
    have e : r (some b) = d b := (t.map ⟨some b,trivial⟩).property b (t.projects ⟨some b,trivial⟩)
    by_contra hn
    have ho := (isClosed_singleton (X := ℝ) (x := r none)).isOpen_compl.preimage cr
    have hh : ∀ y ∈ r ⁻¹' ({r none}ᶜ), none ∈ r ⁻¹' ({r none}ᶜ) := ho
    exact hh (some b) (show r (some b) ≠ r none from fun he => hn (he.symm.trans e)) rfl
  have bad := (eq false).symm.trans (eq true)
  exact zero_ne_one (α := ℝ) bad
