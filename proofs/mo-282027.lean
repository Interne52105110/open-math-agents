import OMAStatements.S_mo_282027
import Mathlib

/-!
Separate disjoint orbits by multiplying coordinate differences, then take an orbit
product for invariance. The character identities descend to the quotient. In rank
one the two possibilities follow by factoring the difference of squares.
-/

open OMA.S_mo_282027 in
theorem OMA.solution : type_of% @OMA.S_mo_282027.main := by
  classical
  have core (K : CharZeroDomain) (d : ℕ) (A : FinWeylAction K d) :
      (∀ p, IsWeylInvariant A (reynoldsPoly A p)) ∧
      ∀ x y, (∀ p, IsWeylInvariant A p → evalPoly K p x = evalPoly K p y) ↔
        WeylOrbitRel A x y := by
    let _ : Add K.carrier := ⟨K.add⟩
    let _ : Mul K.carrier := ⟨K.mul⟩
    let _ : Neg K.carrier := ⟨K.neg⟩
    let _ : Zero K.carrier := ⟨K.zero⟩
    let _ : One K.carrier := ⟨K.one⟩
    let _ : CommRing K.carrier := CommRing.ofMinimalAxioms K.add_assoc K.zero_add
      K.add_left_neg K.mul_assoc K.mul_comm K.one_mul K.left_distrib
    let _ : NoZeroDivisors K.carrier := ⟨fun {a b} => K.mul_eq_zero a b⟩
    let _ : Nontrivial K.carrier := ⟨⟨K.one, K.zero, K.one_ne_zero⟩⟩
    have hs (n : ℕ) (f : Fin n → PolyExpr K d) (x : Fin d → K.carrier) :
        evalPoly K (finPolySum K f) x = finSum K (fun i => evalPoly K (f i) x) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [finPolySum, evalPoly, finSum, ih]
    have he (p : PolyExpr K d) (w : Fin A.order) (x : Fin d → K.carrier) :
        evalPoly K (polyPullback K (A.mat w) p) x = evalPoly K p (weylAct A w x) := by
      induction p with
      | const => rfl
      | coord i => rw [polyPullback, hs]; rfl
      | add p q hp hq => rw [polyPullback, evalPoly, hp, hq, evalPoly]
      | neg p hp => rw [polyPullback, evalPoly, hp, evalPoly]
      | mul p q hp hq => rw [polyPullback, evalPoly, hp, hq, evalPoly]
    have hsum (n : ℕ) (f : Fin n → K.carrier) : finSum K f = ∑ i, f i := by
      induction n with
      | zero => change (0 : K.carrier) = ∑ i, f i; simp
      | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]; rfl
    let e (w : Fin A.order) : Equiv.Perm (Fin A.order) :=
      ⟨fun t => A.mul t w, fun t => A.mul t (A.inv w),
        fun t => by dsimp only; rw [A.mul_assoc, A.mul_inv, A.mul_one],
        fun t => by dsimp only; rw [A.mul_assoc, A.inv_mul, A.mul_one]⟩
    constructor
    · intro p w x
      simp only [reynoldsPoly, hs, hsum, he, weylAct, ← A.act_mul]
      exact Equiv.sum_comp (e w) (fun t => evalPoly K p (weylAct A t x))
    intro x y
    refine ⟨fun h => ?_, fun ⟨w, hw⟩ p hp => (hp w x).symm.trans (congrArg (evalPoly K p) hw)⟩
    by_contra hn
    have sep (s : Finset (Fin A.order)) :
        ∃ p : PolyExpr K d, evalPoly K p y ≠ 0 ∧
          ∀ w ∈ s, evalPoly K p (weylAct A w x) = 0 := by
      induction s using Finset.induction_on with
      | empty => exact ⟨.const K.one, K.one_ne_zero, by simp⟩
      | @insert w s _ ih =>
        obtain ⟨p, hp, hz⟩ := ih
        have hne : weylAct A w x ≠ y := fun hxy => hn ⟨w, hxy⟩
        obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
        refine ⟨.mul p (.add (.coord i) (.const (K.neg (weylAct A w x i)))), ?_, ?_⟩
        · change evalPoly K p y * (y i - weylAct A w x i) ≠ 0
          exact mul_ne_zero hp (sub_ne_zero.mpr (Ne.symm hi))
        · intro t ht
          change evalPoly K p (weylAct A t x) * (weylAct A t x i - weylAct A w x i) = 0
          rcases Finset.mem_insert.mp ht with rfl | ht
          · rw [sub_self, mul_zero]
          · rw [hz t ht, zero_mul]
    obtain ⟨p, hp, hz⟩ := sep Finset.univ
    let q : PolyExpr K d := .add p (.const (K.neg (evalPoly K p y)))
    have prod (s : Finset (Fin A.order)) : ∃ r : PolyExpr K d, ∀ z,
        evalPoly K r z = ∏ w ∈ s, evalPoly K q (weylAct A w z) := by
      induction s using Finset.induction_on with
      | empty => exact ⟨.const K.one, fun _ => by rw [Finset.prod_empty]; rfl⟩
      | @insert w s hw ih =>
        obtain ⟨r, hr⟩ := ih
        refine ⟨.mul (polyPullback K (A.mat w) q) r, fun z => ?_⟩
        rw [evalPoly, he, hr, Finset.prod_insert hw]
        rfl
    obtain ⟨r, hr⟩ := prod Finset.univ
    have inv : IsWeylInvariant A r := by
      intro w z
      simp only [hr, weylAct, ← A.act_mul]
      exact Equiv.prod_comp (e w) (fun t => evalPoly K q (weylAct A t z))
    have hy : evalPoly K r y = 0 := by
      rw [hr]
      apply Finset.prod_eq_zero (Finset.mem_univ A.one)
      rw [weylAct, A.act_one]
      exact sub_self (evalPoly K p y)
    have hx : evalPoly K r x ≠ 0 := by
      rw [hr]
      apply Finset.prod_ne_zero_iff.mpr
      intro w hw
      change evalPoly K p (weylAct A w x) - evalPoly K p y ≠ 0
      rw [hz w hw, zero_sub]
      exact neg_ne_zero.mpr hp
    exact hx ((h r inv).trans hy)
  refine ⟨fun K d A => (core K d A).1, fun K d A => (core K d A).2, ?_, ?_⟩
  · intro K d A S
    have eq (x y) : S.sphRep x = S.sphRep y ↔ WeylOrbitRel A x y := by
      rw [← (core K d A).2]
      constructor
      · intro h p hp
        obtain ⟨δ, hδ⟩ := S.hcImg_surj p hp
        rw [← hδ, ← hδ y, ← S.hcChar_sphRep, ← S.hcChar_sphRep, h]
      · intro h
        apply S.hcChar_inj
        funext δ
        rw [S.hcChar_sphRep, S.hcChar_sphRep]
        exact h _ (S.hcImg_inv δ)
    refine ⟨⟨Quot.lift S.sphRep (fun x y => (eq x y).mpr), ⟨?_, ?_⟩, fun _ => rfl⟩, eq⟩
    · intro a b
      induction a using Quot.ind with
      | _ x =>
        induction b using Quot.ind with
        | _ y => exact fun h => Quot.sound ((eq x y).mp h)
    · intro π
      obtain ⟨x, hx⟩ := S.subrep_surj π
      refine ⟨Quot.mk _ x, S.hcChar_inj (S.sphRep x) π ?_⟩
      funext δ
      exact (S.hcChar_sphRep x δ).trans (hx δ).symm
  · intro K ρ
    let _ : Add K.carrier := ⟨K.add⟩
    let _ : Mul K.carrier := ⟨K.mul⟩
    let _ : Neg K.carrier := ⟨K.neg⟩
    let _ : Zero K.carrier := ⟨K.zero⟩
    let _ : One K.carrier := ⟨K.one⟩
    let _ : CommRing K.carrier := CommRing.ofMinimalAxioms K.add_assoc K.zero_add
      K.add_left_neg K.mul_assoc K.mul_comm K.one_mul K.left_distrib
    let _ : NoZeroDivisors K.carrier := ⟨fun {a b} => K.mul_eq_zero a b⟩
    have act (x : Fin 1 → K.carrier) :
        weylAct (sl2WeylAction K) (⟨1, Nat.lt_succ_self 1⟩) x = -x := by
      funext i
      fin_cases i
      change (0 : K.carrier) + -1 * x 0 = -x 0
      simp
    have orb (x y : Fin 1 → K.carrier) :
        WeylOrbitRel (sl2WeylAction K) x y ↔ x = y ∨ -x = y := by
      constructor
      · rintro ⟨w, rfl⟩
        change Fin 2 at w
        fin_cases w
        · exact Or.inl ((sl2WeylAction K).act_one x).symm
        · exact Or.inr (act x).symm
      · rintro (rfl | rfl)
        · exact ⟨(sl2WeylAction K).one, (sl2WeylAction K).act_one x⟩
        · exact ⟨⟨1, Nat.lt_succ_self 1⟩, act x⟩
    have cas (x y : Fin 1 → K.carrier) :
        evalPoly K (sl2CasimirPoly K ρ) x = evalPoly K (sl2CasimirPoly K ρ) y ↔
          WeylOrbitRel (sl2WeylAction K) x y := by
      rw [orb]
      change x 0 * x 0 + -(ρ * ρ) = y 0 * y 0 + -(ρ * ρ) ↔ _
      rw [add_left_inj, ← sq, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
      constructor
      · rintro (h | h)
        · left; funext i; fin_cases i; exact h
        · right; funext i; fin_cases i; exact neg_eq_iff_eq_neg.mpr h
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · right; simp
    exact ⟨fun w x => ((cas x _).mpr ⟨w, rfl⟩).symm, cas⟩
