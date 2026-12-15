import OMAStatements.S_mo_490891
import Mathlib

/-!
For completeness represent each formula by the set of formulas implying it.
Inclusion recovers implication, and the Hilbert rules give the lattice operations
and their adjunction. Substitution then gives validity of the extra schemas.
-/

open OMA.S_mo_490891 OMA.S_mo_490891.Formula OMA.S_mo_490891.Provable in
theorem OMA.solution : type_of% @OMA.S_mo_490891.main := by
  classical
  intro L f
  constructor
  · intro hf H _ hL v
    induction hf with
    | ax_extra h σ =>
      have sub (a : Formula) : eval v (subst σ a) = eval (fun i => eval v (σ i)) a := by
        induction a <;> simp_all only [subst, eval]
      rw [sub]
      exact hL _ h _
    | ax_top => rfl
    | ax_k => exact himp_eq_top_iff.mpr le_himp
    | ax_and_left => exact himp_eq_top_iff.mpr inf_le_left
    | ax_and_right => exact himp_eq_top_iff.mpr inf_le_right
    | ax_or_left => exact himp_eq_top_iff.mpr le_sup_left
    | ax_or_right => exact himp_eq_top_iff.mpr le_sup_right
    | ax_and_intro => exact himp_eq_top_iff.mpr (le_himp_iff.mpr le_rfl)
    | ax_bot => exact himp_eq_top_iff.mpr bot_le
    | ax_s a b c =>
      simp only [eval, himp_eq_top_iff, le_himp_iff]
      apply le_trans _ (himp_inf_le (a := eval v b) (b := eval v c))
      apply le_inf
      · exact le_himp_iff.mp inf_le_left
      · exact le_trans (inf_le_inf_right _ inf_le_right) himp_inf_le
    | ax_or_elim a b c =>
      simp only [eval, himp_eq_top_iff, le_himp_iff, inf_sup_left]
      exact sup_le ((inf_le_inf_right _ inf_le_left).trans himp_inf_le)
        ((inf_le_inf_right _ inf_le_right).trans himp_inf_le)
    | mp _ _ h g => exact top_le_iff.mp (g.ge.trans (himp_eq_top_iff.mp h))
  intro valid
  let R := fun a b => Provable L (.imp a b)
  have liftP {a : Formula} (b : Formula) (h : Provable L a) : R b a := mp (ax_k a b) h
  have ap {a b c} (h : R a (.imp b c)) (g : R a b) : R a c :=
    mp (mp (ax_s a b c) h) g
  have reflP (a) : R a a := ap (ax_k a (.imp a a)) (ax_k a a)
  have tr {a b c} (h : R a b) (g : R b c) : R a c := ap (liftP a g) h
  have curryP (a b c) : R a (.imp b c) ↔ R (.and a b) c := by
    constructor
    · exact fun h => ap (tr (ax_and_left a b) h) (ax_and_right a b)
    · intro h
      exact tr (ax_and_intro a b) (mp (ax_s b (.and a b) c) (liftP b h))
  let D := fun a => {b | R b a}
  let H := Set.range D
  let d : Formula → H := fun a => ⟨D a, a, rfl⟩
  let r : H → Formula := fun x => x.property.choose
  have dr (x : H) : d (r x) = x := Subtype.ext x.property.choose_spec
  have rel (a b) : d a ≤ d b ↔ R a b :=
    ⟨fun h => h (show a ∈ D a from reflP a), fun h _ g => tr g h⟩
  have left (a : Formula) (x : H) : d a ≤ x ↔ R a (r x) := by
    rw [← rel, dr]
  have right (x : H) (a : Formula) : x ≤ d a ↔ R (r x) a := by
    rw [← rel, dr]
  let alg : HeytingAlgebra H :=
    { (inferInstance : PartialOrder H) with
      top := d .top
      bot := d .bot
      le_top := fun x => (right x _).mpr (liftP _ ax_top)
      bot_le := fun x => (left _ x).mpr (ax_bot _)
      inf := fun x y => d (.and (r x) (r y))
      sup := fun x y => d (.or (r x) (r y))
      inf_le_left := fun x y => (left _ x).mpr (ax_and_left _ (r y))
      inf_le_right := fun x y => (left _ y).mpr (ax_and_right (r x) _)
      le_sup_left := fun x y => (right x _).mpr (ax_or_left _ (r y))
      le_sup_right := fun x y => (right y _).mpr (ax_or_right (r x) _)
      le_inf := by
        intro x y z h g
        rw [← dr x, ← dr y, rel] at h
        rw [← dr x, ← dr z, rel] at g
        exact (right x _).mpr (ap (tr h (ax_and_intro _ _)) g)
      sup_le := by
        intro x y z h g
        rw [← dr x, ← dr z, rel] at h
        rw [← dr y, ← dr z, rel] at g
        exact (left _ z).mpr (mp (mp (ax_or_elim _ _ _) h) g)
      himp := fun x y => d (.imp (r x) (r y))
      compl := fun x => d (.imp (r x) (r (d .bot)))
      himp_bot := fun _ => rfl
      le_himp_iff := fun x y z => (right x _).trans ((curryP _ _ _).trans (left _ z).symm) }
  have meet (a b) : d (.and a b) = d a ⊓ d b := by
    apply le_antisymm
    · exact le_inf ((rel _ _).mpr (ax_and_left _ _)) ((rel _ _).mpr (ax_and_right _ _))
    · apply (right _ _).mpr
      exact ap (tr ((right _ _).mp inf_le_left) (ax_and_intro _ _))
        ((right _ _).mp inf_le_right)
  have joinP (a b) : d (.or a b) = d a ⊔ d b := by
    apply le_antisymm
    · exact (left _ _).mpr (mp (mp (ax_or_elim _ _ _) ((left _ _).mp le_sup_left))
        ((left _ _).mp le_sup_right))
    · exact sup_le ((rel _ _).mpr (ax_or_left _ _)) ((rel _ _).mpr (ax_or_right _ _))
  have arrow (a b) : d (.imp a b) = d a ⇨ d b := by
    apply eq_of_forall_le_iff
    intro x
    rw [right, curryP, ← rel, meet, dr, le_himp_iff]
  have sem (σ : ℕ → Formula) (a : Formula) :
      eval (fun i => d (σ i)) a = d (subst σ a) := by
    induction a with
    | var => rfl
    | top => rfl
    | bot => rfl
    | and a b ha hb => rw [eval, subst, ha, hb, meet]
    | or a b ha hb => rw [eval, subst, ha, hb, joinP]
    | imp a b ha hb => rw [eval, subst, ha, hb, arrow]
  have schemas : ∀ a ∈ L, ValidIn H a := by
    intro a ha v
    have e : v = fun i => d (r (v i)) := funext fun i => (dr _).symm
    rw [e, sem (fun i => r (v i))]
    exact top_le_iff.mp ((rel .top _).mpr (liftP _ (ax_extra ha _)))
  have h := valid H schemas (fun i => d (.var i))
  have sid (a : Formula) : subst Formula.var a = a := by
    induction a <;> simp_all only [subst]
  rw [sem Formula.var, sid] at h
  exact mp ((rel .top f).mp h.ge) ax_top
