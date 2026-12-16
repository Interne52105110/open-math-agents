import OMAStatements.S_mo_504608
import Mathlib

/-!
Evaluate on the two coordinate families to recover each vector and its integrality.
Descend this equivalence to quotients and translate divisors by a multiple of the base point.
-/

open OMA.S_mo_504608 in
theorem OMA.solution : type_of% @OMA.S_mo_504608.main := by
  classical
  let E (R : Type) [CommRing R] {g : ℕ} (i : Fin g) : (Fin g → R) × (Fin g → R) :=
    (fun j => if i = j then 1 else 0, 0)
  let F (R : Type) [CommRing R] {g : ℕ} (i : Fin g) : (Fin g → R) × (Fin g → R) :=
    (0, fun j => if i = j then 1 else 0)
  have dec {R : Type} [CommRing R] {g : ℕ} (v : (Fin g → R) × (Fin g → R)) :
      (∑ i, (v.1 i • E R i + v.2 i • F R i)) = v := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, E, F]
  have z1 (g) (x : OMA.S_mo_504608.Lattice g) (i : Fin g) : poincareMu g x (F ℤ i) = x.1 i := by
    change sympFormZ g x _ = _
    simp [sympFormZ, F]
  have z2 (g) (x : OMA.S_mo_504608.Lattice g) (i : Fin g) : poincareMu g x (E ℤ i) = -x.2 i := by
    change sympFormZ g x _ = _
    simp [sympFormZ, E]
  have r1 (g) (x : RealH1 g) (i : Fin g) : sympDualR g x (F ℝ i) = x.1 i := by
    change sympFormR g x _ = _
    simp [sympFormR, F]
  have r2 (g) (x : RealH1 g) (i : Fin g) : sympDualR g x (E ℝ i) = -x.2 i := by
    change sympFormR g x _ = _
    simp [sympFormR, E]
  have recR (g) (p : RealH1Cohom g) :
      sympDualR g (fun i => p (F ℝ i), fun i => -p (E ℝ i)) = p := by
    apply LinearMap.ext
    intro v
    rw [← dec v]
    simp only [map_sum, map_add, map_smul, r1, r2, neg_neg]
  have bij (g) : Function.Bijective (sympDualR g) := by
    constructor
    · intro x y h
      ext i
      · rw [← r1 g x, h, r1]
      · apply neg_injective
        rw [← r2 g x, h, r2]
    · exact fun p => ⟨_, recR g p⟩
  have intg (g) (p : RealH1Cohom g) : p ∈ integralDualSubgroup g ↔
      ∃ x : OMA.S_mo_504608.Lattice g, sympDualR g (embedLattice g x) = p := by
    constructor
    · intro h
      choose a ha using fun i : Fin g => h (F ℤ i)
      choose b hb using fun i : Fin g => h (E ℤ i)
      have ef (i : Fin g) : embedLattice g (F ℤ i) = F ℝ i := by
        ext j <;> simp [embedLattice, F]
      have ee (i : Fin g) : embedLattice g (E ℤ i) = E ℝ i := by
        ext j <;> simp [embedLattice, E]
      refine ⟨(a, fun i => -b i), ?_⟩
      refine Eq.trans (congrArg (sympDualR g) ?_) (recR g p)
      ext i
      · change (a i : ℝ) = _
        rw [← ha, ef]
      · change ((-b i : ℤ) : ℝ) = _
        rw [Int.cast_neg, ← hb, ee]
    · rintro ⟨x,rfl⟩ y
      refine ⟨sympFormZ g x y, ?_⟩
      change sympFormR g _ _ = _
      simp [sympFormR, sympFormZ, embedLattice]
  have tor (g) : ∃ Φ : JacTorus g ≃+ DualJacTorus g, ∀ v : RealH1 g,
      Φ (QuotientAddGroup.mk v) = QuotientAddGroup.mk (sympDualR g v) := by
    let e := LinearEquiv.ofBijective (sympDualR g) (bij g) |>.toAddEquiv
    have h : (latticeSubgroup g).map e.toAddMonoidHom = integralDualSubgroup g := by
      ext p
      rw [intg]
      constructor
      · rintro ⟨_, ⟨x,rfl⟩, rfl⟩
        exact ⟨x,rfl⟩
      · rintro ⟨x,rfl⟩
        exact ⟨_, ⟨x,rfl⟩, rfl⟩
    exact ⟨QuotientAddGroup.congr _ _ e h, fun _ => rfl⟩
  refine ⟨?_, ?_, intg, tor, ?_, ?_, ?_, ?_⟩
  · intro g x y
    constructor
    · simp [sympFormZ, mul_comm]
    · unfold sympFormZ
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
  · intro g
    constructor
    · intro x y h
      ext i
      · rw [← z1 g x, h, z1]
      · apply neg_injective
        rw [← z2 g x, h, z2]
    · intro p
      refine ⟨(fun i => p (F ℤ i), fun i => -p (E ℤ i)), ?_⟩
      apply AddMonoidHom.ext
      intro v
      rw [← dec v]
      simp only [map_sum, map_add, map_zsmul, z1, z2, neg_neg]
  · intro X g u c D h
    have eq : abelJacobiExt (fun p => u p + c) = abelJacobiExt u +
        (zmultiplesHom (JacTorus g) c).comp divDeg := by
      ext p
      simp [abelJacobiExt, divDeg]
    rw [eq, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, h, map_zero, add_zero]
  · intro X g u p d h
    let a := Finsupp.single p d
    have hd : divDeg a = d := by simp [a, divDeg]
    have hu : abelJacobiExt u a = 0 := by simp [a, abelJacobiExt, h]
    refine ⟨⟨fun D => ⟨D.val + a, by rw [map_add, D.property, hd, zero_add]⟩,
      fun D => ⟨D.val - a, by rw [map_sub, D.property, hd, sub_self]⟩,
      fun D => Subtype.ext (add_sub_cancel_right _ _),
      fun D => Subtype.ext (sub_add_cancel _ _)⟩, ?_⟩
    intro D
    change abelJacobiExt u (D.val + a) = _
    rw [map_add, hu, add_zero]
  · let v : RealH1 1 := (fun _ => 1/2, fun _ => 0)
    have h : halfPeriod1 ≠ 0 := by
      intro eq
      obtain ⟨x,hx⟩ := (QuotientAddGroup.eq_zero_iff v (N := latticeSubgroup 1)).mp eq
      have e : (x.1 0 : ℝ) = 1/2 := congrArg (fun y : RealH1 1 => y.1 0) hx
      have t : x.1 0 * 2 = 1 := by exact_mod_cast (show (x.1 0 : ℝ) * 2 = 1 by linarith)
      omega
    refine ⟨h, ?_, ?_⟩
    · change QuotientAddGroup.mk (s := latticeSubgroup 1) (v+v) = 0
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      refine ⟨(fun _ => 1, fun _ => 0), ?_⟩
      ext i <;> norm_num [embedLattice, v]
    · obtain ⟨e,he⟩ := tor 1
      rw [← he]
      exact fun heq => h (e.injective (heq.trans (map_zero e).symm))
  · change sympFormZ 1 _ _ = 1 ∧ sympFormZ 2 _ _ = 1
    norm_num [sympFormZ, Fin.sum_univ_two]
