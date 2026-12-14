import OMAStatements.S_mo_150180
import Mathlib

/-!
The lifted subgroup is discrete because multiplication by N maps it
injectively and continuously into the original discrete lattice.
Taking the identity scalar gives an inverse, since the lifted subgroup
recovers the target up to the scalar of the isogeny.
-/

open OMA.S_mo_150180 Complex in
theorem OMA.solution : type_of% @OMA.S_mo_150180.main := by
  intro N hN
  have build : ∀ x : Enhanced N, ∃ f : CyclicIsogeny N,
      f.source = x.curve ∧ f.scalar = 1 ∧ f.target.periods = x.liftedPeriods ∧
      f.enhanced = x := by
    intro x
    have le : x.curve.periods ≤ x.liftedPeriods := by
      intro z hz
      change (z : ℂ ⧸ x.curve.periods) ∈ x.level
      rw [(QuotientAddGroup.eq_zero_iff z).mpr hz]
      exact x.level.zero_mem
    have mul : ∀ z : x.liftedPeriods, N • (z : ℂ) ∈ x.curve.periods := by
      intro z
      let p : x.level := ⟨QuotientAddGroup.mk' x.curve.periods z.val, z.property⟩
      have hp : N • p = 0 := (congrArg (fun k : ℕ => k • p) x.order.symm).trans card_nsmul_eq_zero'
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change QuotientAddGroup.mk' x.curve.periods (N • z.val) = 0
      rw [map_nsmul]
      exact congrArg Subtype.val hp
    have disc : DiscreteTopology x.liftedPeriods := by
      let _ := x.curve.discrete
      let j : x.liftedPeriods → x.curve.periods := fun z => ⟨_, mul z⟩
      have cj : Continuous j := by unfold j; fun_prop
      have inj : Function.Injective j := by
        intro a b hab
        have eq : N • a.val = N • b.val := congrArg Subtype.val hab
        rw [nsmul_eq_mul, nsmul_eq_mul] at eq
        exact Subtype.ext (mul_left_cancel₀ (by exact_mod_cast hN.ne' : (N : ℂ) ≠ 0) eq)
      apply discreteTopology_iff_isOpen_singleton.mpr
      intro a
      have ep : j ⁻¹' ({j a} : Set x.curve.periods) = {a} := by
        ext b
        exact inj.eq_iff
      rw [← ep]
      exact (isOpen_discrete _).preimage cj
    let L : PeriodLattice := ⟨x.liftedPeriods, disc, by
      apply top_unique
      rw [← x.curve.spans]
      exact Submodule.span_mono le⟩
    have inc : x.curve.periods ≤ L.periods.comap (scale 1) := by
      intro z hz
      change (↑(1 : ℂˣ) : ℂ) * z ∈ x.liftedPeriods
      simpa using le hz
    have ker : (pointMap 1 inc).ker = x.level := by
      ext p
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective p
      change ((scale 1 z : ℂ) : ℂ ⧸ L.periods) = 0 ↔ _
      rw [QuotientAddGroup.eq_zero_iff]
      have ez : scale 1 z = z := one_mul z
      rw [ez]
      rfl
    refine ⟨⟨x.curve, L, 1, inc, by rw [ker]; exact x.cyclic,
      by rw [ker]; exact x.order⟩, rfl, rfl, rfl, ?_⟩
    simp only [CyclicIsogeny.enhanced, ker]
  choose B hB using build
  have lift : ∀ (f : CyclicIsogeny N) (z : ℂ),
      z ∈ f.enhanced.liftedPeriods ↔ scale f.scalar z ∈ f.target.periods :=
    fun f z => QuotientAddGroup.eq_zero_iff (scale f.scalar z)
  have rel : ∀ f g : CyclicIsogeny N, IsogenyIso f g ↔ EnhancedIso f.enhanced g.enhanced := by
    intro f g
    constructor
    · rintro ⟨a, b, ha, hb, eq⟩
      refine ⟨a, ha, fun z => ?_⟩
      rw [lift, lift, show scale g.scalar (scale a z) = scale b (scale f.scalar z) by
        change (g.scalar : ℂ) * (a * z) = (b : ℂ) * (f.scalar * z)
        rw [← mul_assoc, ← mul_assoc]
        exact congrArg (fun u : ℂˣ => (u : ℂ) * z) eq.symm]
      exact hb _
    · rintro ⟨a, ha, hb⟩
      refine ⟨a, g.scalar * a * f.scalar⁻¹, ha, ?_, by group⟩
      intro z
      specialize hb (scale f.scalar⁻¹ z)
      rw [lift, lift] at hb
      simpa [scale, mul_assoc] using hb
  have be := fun x => (hB x).2.2.2
  refine ⟨⟨Quot.map CyclicIsogeny.enhanced (fun f g => (rel f g).mp),
    Quot.map B (fun x y h => (rel _ _).mpr (by rwa [be, be])),
    ?_, ?_⟩, fun _ => rfl, fun x => ⟨B x, (hB x).1, (hB x).2.1, (hB x).2.2.1, rfl⟩⟩
  · intro q
    induction q using Quot.inductionOn with
    | _ f =>
      apply Quot.sound
      apply (rel _ _).mpr
      rw [be]
      exact ⟨1, fun z => by simp [scale], fun z => by simp [scale]⟩
  · intro q
    induction q using Quot.inductionOn with
    | _ x =>
      change Quot.mk _ (B x).enhanced = Quot.mk _ x
      rw [be]
