import OMAStatements.S_mo_103984
import Mathlib

/-!
Compare two decompositions into a subgroup element and a transversal entry.
Transport a transversal by the conjugating element to obtain the intertwiner.
In the Klein group example an intertwiner must have two equal rows.
-/

open OMA.S_mo_103984 in
theorem OMA.solution : type_of% @OMA.S_mo_103984.main := by
  have prod {A : Type} [CommGroup A] (n : ℕ) (f : Fin n → A) :
      prodFin n f = ∏ i, f i := by
    induction n with
    | zero => simp [prodFin]
    | succ n ih => rw [prodFin, ih, Fin.prod_univ_castSucc]
  have det {A : Type} [CommGroup A] {n : ℕ} (M N : MonomialMat A n)
      (hm : IsMonomialMat M) :
      monomialDet (monomialMul M N) = monomialDet M * monomialDet N := by
    simp only [monomialDet, prod, monomialMul, Finset.prod_mul_distrib]
    exact congrArg ((∏ x, M.diag x) * ·) (Equiv.prod_comp (Equiv.ofBijective M.perm hm) N.diag)
  have unique {G A : Type} [Group G] [CommGroup A] {n : ℕ} (D : TransferData G A n)
      {a b : G} {i j : Fin n} (ha : D.K a) (hb : D.K b)
      (h : a * D.T i = b * D.T j) : i = j ∧ a = b := by
    have e : i = j := by
      apply D.coset_unique
      rw [show D.T i * (D.T j)⁻¹ = a⁻¹ * b by
        calc
          _ = a⁻¹ * (a * D.T i) * (D.T j)⁻¹ := by group
          _ = _ := by rw [h]; group]
      exact D.mul_mem (D.inv_mem ha) hb
    subst j
    exact ⟨rfl, mul_right_cancel h⟩
  have fixp {G A : Type} [Group G] [CommGroup A] {n : ℕ} (D : TransferData G A n)
      (g : G) (i : Fin n) : D.act g i = i ↔ D.K (D.T i * g * (D.T i)⁻¹) := by
    constructor
    · intro h
      simpa only [h] using D.act_spec g i
    · intro h
      exact (unique D (D.act_spec g i) h (by group)).1
  have bij {G A : Type} [Group G] [CommGroup A] {n : ℕ} (D : TransferData G A n)
      (g : G) : IsMonomialMat (inducedMonomial D g) := by
    change Function.Bijective (D.act g)
    apply Finite.injective_iff_bijective.mp
    intro i j h
    apply D.coset_unique
    have a := D.act_spec g i
    rw [h] at a
    convert D.mul_mem a (D.inv_mem (D.act_spec g j)) using 1
    group
  have transport {G A : Type} [Group G] [CommGroup A] {n : ℕ}
      (D E : TransferData G A n) (x : G) (hk : ∀ k, E.K k ↔ D.K (x * k * x⁻¹))
      (hm : ∀ k, E.K k → E.μ k = D.μ (x * k * x⁻¹)) :
      ∃ M : MonomialMat A n, IsMonomialMat M ∧ ∀ g,
        monomialMul M (inducedMonomial D g) = monomialMul (inducedMonomial E g) M := by
    choose p hp using fun i => D.coset_cover (x * E.T i)
    let a := fun i => x * E.T i * (D.T (p i))⁻¹
    refine ⟨⟨p, fun i => D.μ (a i)⟩, ?_, ?_⟩
    · change Function.Bijective p
      apply Finite.injective_iff_bijective.mp
      intro i j h
      apply E.coset_unique
      apply (hk _).mpr
      have u := hp i
      rw [h] at u
      convert D.mul_mem u (D.inv_mem (hp j)) using 1
      group
    · intro g
      have step (i : Fin n) := unique D (i := D.act g (p i)) (j := p (E.act g i)) (D.mul_mem (hp i) (D.act_spec g (p i)))
        (D.mul_mem ((hk _).mp (E.act_spec g i)) (hp (E.act g i))) (by group)
      apply congrArg₂ MonomialMat.mk
      · exact funext fun i => (step i).1
      · funext i
        change D.μ (a i) * D.μ (cocycle D (p i) g) =
          E.μ (cocycle E i g) * D.μ (a (E.act g i))
        unfold a cocycle
        rw [hm _ (E.act_spec g i), ← D.μ_mul (hp i) (D.act_spec g (p i)),
          ← D.μ_mul ((hk _).mp (E.act_spec g i)) (hp (E.act g i))]
        exact congrArg D.μ (step i).2
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro G A _ _ n D
    have mul (g h : G) : inducedMonomial D (g * h) =
        monomialMul (inducedMonomial D g) (inducedMonomial D h) := by
      have step (i : Fin n) := unique D (i := D.act (g * h) i) (j := D.act h (D.act g i)) (D.act_spec (g * h) i)
        (D.mul_mem (D.act_spec g i) (D.act_spec h (D.act g i))) (by group)
      apply congrArg₂ MonomialMat.mk
      · exact funext fun i => (step i).1
      · funext i
        exact (congrArg D.μ (step i).2).trans (D.μ_mul (D.act_spec g i) (D.act_spec h _))
    have one : inducedMonomial D 1 = monomialOne := by
      have e (i : Fin n) := (fixp D 1 i).mpr (by simpa using D.one_mem)
      have u : D.μ 1 = 1 := by
        have h := D.μ_mul D.one_mem D.one_mem
        simpa using h.symm
      apply congrArg₂ MonomialMat.mk
      · exact funext e
      · funext i
        change D.μ (cocycle D i 1) = 1
        simp [cocycle, e, u]
    have tm (g h : G) : transfer D (g * h) = transfer D g * transfer D h := by
      change monomialDet (inducedMonomial D (g * h)) = _
      rw [mul]
      exact det _ _ (bij D g)
    refine ⟨bij D, one, mul, det, fun _ => rfl, tm, ?_, ?_⟩
    · intro g h
      have t : transfer D 1 = 1 := by simpa using (tm 1 1).symm
      rw [tm, tm, tm, mul_right_comm (transfer D g), ← tm g, mul_assoc, ← tm h]
      simp [t]
    · intro E hk hm
      obtain ⟨M, b, e⟩ := transport D E 1 (by simpa using fun k => (hk k).symm)
        (by simpa using fun k h => (hm k ((hk k).mpr h)).symm)
      refine ⟨⟨M, b, e⟩, fun g => ?_⟩
      have h := congrArg monomialDet (e g)
      rw [det _ _ b, det _ _ (bij E g), mul_comm _ (monomialDet M)] at h
      exact mul_left_cancel h
  · intro G A _ _ n D g
    have e : inducedMonomial D g = monomialOne ↔ CoreGL D g := by
      constructor
      · intro h x
        obtain ⟨i, hi⟩ := D.coset_cover x
        have p : D.act g i = i := congrFun (congrArg MonomialMat.perm h) i
        have u : D.μ (cocycle D i g) = 1 := congrFun (congrArg MonomialMat.diag h) i
        unfold cocycle at u
        rw [p] at u
        have b := (fixp D g i).mp p
        rw [show x * g * x⁻¹ = x * (D.T i)⁻¹ * (D.T i * g * (D.T i)⁻¹) *
          (x * (D.T i)⁻¹)⁻¹ by group]
        refine ⟨D.mul_mem (D.mul_mem hi b) (D.inv_mem hi), ?_⟩
        rw [D.μ_mul (D.mul_mem hi b) (D.inv_mem hi), D.μ_mul hi b, u, mul_one,
          ← D.μ_mul hi (D.inv_mem hi), mul_inv_cancel]
        simpa using (D.μ_mul D.one_mem D.one_mem).symm
      · intro h
        have p (i : Fin n) := (fixp D g i).mpr (h (D.T i)).1
        apply congrArg₂ MonomialMat.mk
        · exact funext p
        · funext i
          change D.μ (cocycle D i g) = 1
          unfold cocycle
          rw [p]
          exact (h _).2
    refine ⟨e, fun h => ?_⟩
    change monomialDet (inducedMonomial D g) = 1
    rw [e.mpr h]
    simp [monomialDet, monomialOne, prod]
  ·
    let D : TransferData Z4 Z2 2 := {
      K := fun g => (match g with | .z0 | .z2 => true | _ => false) = true
      one_mem := rfl
      mul_mem := by intro x y; cases x <;> cases y <;> decide
      inv_mem := by intro x; cases x <;> decide
      μ := fun _ => 1
      μ_mul := by intros; rfl
      T := fun i => if i = 0 then .z0 else .z1
      act := fun g i => match g with | .z0 | .z2 => i | _ => i.rev
      act_spec := by intro g; cases g <;> decide
      coset_unique := by decide
      coset_cover := by intro g; cases g <;> decide }
    exact ⟨D, .z1, rfl, fun h => (by have v : false = true := (h 1).1; contradiction)⟩
  ·
    let D : TransferData V4 Z2 2 := {
      K := fun g => (match g with | .e | .a => true | _ => false) = true
      one_mem := rfl
      mul_mem := by intro x y; cases x <;> cases y <;> decide
      inv_mem := by intro x; cases x <;> decide
      μ := fun _ => 1
      μ_mul := by intros; rfl
      T := fun i => if i = 0 then .e else .b
      act := fun g i => match g with | .e | .a => i | _ => i.rev
      act_spec := by intro g; cases g <;> decide
      coset_unique := by decide
      coset_cover := by intro g; cases g <;> decide }
    let E : TransferData V4 Z2 2 := {
      K := fun g => (match g with | .e | .b => true | _ => false) = true
      one_mem := rfl
      mul_mem := by intro x y; cases x <;> cases y <;> decide
      inv_mem := by intro x; cases x <;> decide
      μ := fun _ => 1
      μ_mul := by intros; rfl
      T := fun i => if i = 0 then .e else .a
      act := fun g i => match g with | .e | .b => i | _ => i.rev
      act_spec := by intro g; cases g <;> decide
      coset_unique := by decide
      coset_cover := by intro g; cases g <;> decide }
    refine ⟨D, E, fun _ => rfl, ?_⟩
    rintro ⟨P, Q, h, _, e⟩
    have row (j : Fin 2) : P 0 j = P 1 j := by
      have u := congrFun (congrFun (e .a) 0) j
      have left (a b : Bool × Bool) :
          f2z2Add (f2z2Mul a f2z2One) (f2z2Mul b f2z2Zero) = a := by revert a b; decide
      have right (a b : Bool × Bool) :
          f2z2Add (f2z2Mul a f2z2Zero) (f2z2Mul b f2z2One) = b := by revert a b; decide
      have swap (a b : Bool × Bool) :
          f2z2Add (f2z2Mul f2z2Zero a) (f2z2Mul f2z2One b) = b := by revert a b; decide
      fin_cases j
      · exact (left (P 0 0) (P 0 1)).symm.trans (u.trans (swap (P 0 0) (P 1 0)))
      · exact (right (P 0 0) (P 0 1)).symm.trans (u.trans (swap (P 0 1) (P 1 1)))
    have a := congrFun (congrFun h 0) 0
    have b := congrFun (congrFun h 1) 0
    unfold mat2Mul at a b
    rw [row, row, b] at a
    have v : false = true := congrArg Prod.fst a
    contradiction
  · intro G A _ _ n D E
    constructor
    · rintro ⟨M, b, e⟩
      obtain ⟨i, _⟩ := E.coset_cover 1
      let x := D.T (M.perm i) * (E.T i)⁻¹
      let g := fun k => (E.T i)⁻¹ * k * E.T i
      have p (k : G) : D.act (g k) (M.perm i) = M.perm (E.act (g k) i) :=
        congrFun (congrArg MonomialMat.perm (e (g k))) i
      have a (k : G) : E.act (g k) i = i ↔ E.K k := by
        rw [fixp, show E.T i * g k * (E.T i)⁻¹ = k by unfold g; group]
      have u (k : G) : D.T (M.perm i) * g k * (D.T (M.perm i))⁻¹ = x * k * x⁻¹ := by
        unfold g x
        group
      refine ⟨x, fun k => ?_, fun k hk => ?_⟩
      · rw [← u, ← fixp, p, ← a]
        exact ⟨congrArg M.perm, b.1 _ _⟩
      · have d : M.diag i * D.μ (cocycle D (M.perm i) (g k)) =
            E.μ (cocycle E i (g k)) * M.diag (E.act (g k) i) :=
          congrFun (congrArg MonomialMat.diag (e (g k))) i
        unfold cocycle at d
        rw [p, (a k).mpr hk, u, show E.T i * g k * (E.T i)⁻¹ = k by unfold g; group,
          mul_comm (M.diag i)] at d
        exact (mul_right_cancel d).symm
    · rintro ⟨x, hk, hm⟩
      exact transport D E x hk hm
