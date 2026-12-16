import OMAStatements.S_mo_227900
import Mathlib

/-!
Use well-founded induction for rigidity. The unique empty index has
equal masses under permutations, hence zero mass by finite additivity.
The point mass at the binary membership structure supplies the last example.
-/

open OMA.S_mo_227900 in
theorem OMA.solution : type_of% @OMA.S_mo_227900.main := by
  classical
  have unique (E F : BinStruct) (wf : WellFoundedStruct E) (ex : Extensional F)
      (f g : StructIso E F) (x : ℕ) : f.toFun x = g.toFun x := by
    induction x using WellFounded.induction wf with
    | h x ih =>
      apply ex
      intro z
      have aux (a b : StructIso E F)
          (hb : ∀ y, E y x = true → a.toFun y = b.toFun y)
          (hz : F z (a.toFun x) = true) : F z (b.toFun x) = true := by
        have h := a.map_rel (a.invFun z) x
        rw [a.right_inv, hz] at h
        have e := b.map_rel (a.invFun z) x
        rw [← hb _ h, a.right_inv] at e
        exact e.symm.trans h
      exact Bool.eq_iff_iff.mpr ⟨aux f g ih, aux g f (fun y hy => (ih y hy).symm)⟩
  have ack : IsCTMCode ackermannStruct := by
    refine ⟨Subrelation.wf ?_ Nat.lt_wfRel.wf, fun x y h => Nat.eq_of_testBit_eq h,
      0, fun y => Nat.testBit_eq_false_of_lt (Nat.two_pow_pos y)⟩
    intro x y h
    change x < y
    by_contra! e
    have b := Nat.testBit_eq_false_of_lt (lt_of_le_of_lt e (Nat.lt_two_pow_self (n := x)))
    exact Bool.noConfusion (b.symm.trans h)
  have sw (k : ℕ) (E : BinStruct) :
      emptySetEvent 0 (logicAct (permSwap 0 k) E) ↔ emptySetEvent k E := by
    let g := permSwap 0 k
    have e : g.invFun 0 = k := by simp [g,permSwap]
    change (∀ y, E (g.invFun y) (g.invFun 0) = false) ↔ _
    rw [e]
    exact ⟨fun h y => by simpa only [g.left_inv] using h (g.toFun y),
      fun h y => h _⟩
  let v := fun q : QNonneg => (q.num : ℚ) / q.den
  have pos (q : QNonneg) : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have eq (a b : QNonneg) : qEq a b ↔ v a = v b := by
    unfold qEq v
    rw [div_eq_div_iff (pos a).ne' (pos b).ne']
    norm_cast
  have le (a b : QNonneg) : qLe a b ↔ v a ≤ v b := by
    unfold qLe v
    rw [div_le_div_iff₀ (pos a) (pos b)]
    norm_cast
  have z : v qZero = 0 := by simp [v,qZero]
  have o : v qOne = 1 := by simp [v,qOne]
  have add (a b : QNonneg) : v (qAdd a b) = v a + v b := by
    unfold v qAdd
    simp only [Nat.cast_add, Nat.cast_mul]
    have ha := (pos a).ne'
    have hb := (pos b).ne'
    field_simp
  have sum (f : ℕ → QNonneg) (n : ℕ) :
      v (sumQ n (fun i => f i.val)) = ∑ i ∈ Finset.range n, v (f i) := by
    induction n with
    | zero => rw [sumQ,z,Finset.range_zero,Finset.sum_empty]
    | succ n ih => rw [sumQ,add,Finset.sum_range_succ,← ih]
  have no (X : BinStruct → Prop) (hx : ∀ E, X E → IsCTMCode E)
      (μ : ProbMeasure X) : ¬ IsPermInvariant μ := by
    intro inv
    have same (k : ℕ) : v (μ.val (emptySetEvent k)) = v (μ.val (emptySetEvent 0)) := by
      have h := inv (permSwap 0 k) (emptySetEvent 0)
      rw [funext (fun E => propext (sw k E))] at h
      exact (eq _ _).mp h
    have one := (eq _ _).mp μ.val_X
    rw [o] at one
    have lim (n : ℕ) : (n : ℚ) * v (μ.val (emptySetEvent 0)) ≤ 1 := by
      have h := (eq _ _).mp (μ.disjoint_fin_sum n emptySetEvent (by
        intro j k E _ _ hE hj hk
        exact (hx E hE).2.1 j k fun i => (hj i).trans (hk i).symm))
      rw [sum (fun i => μ.val (emptySetEvent i))] at h
      simp only [same,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
      rw [← h, ← one]
      exact (le _ _).mp (μ.mono fun _ hE _ => hE)
    have h0 : v (μ.val (emptySetEvent 0)) = 0 := by
      have nn : 0 ≤ v (μ.val (emptySetEvent 0)) := by unfold v; positivity
      by_contra hn
      have hp := lt_of_le_of_ne nn (Ne.symm hn)
      obtain ⟨n,hn'⟩ := exists_nat_gt (1 / v (μ.val (emptySetEvent 0)))
      exact (not_lt_of_ge (lim n)) ((div_lt_iff₀ hp).mp hn')
    have h := (eq _ _).mp (μ.countable_zero emptySetEvent
      (fun E hE => (hx E hE).2.2) (fun k => (eq _ _).mpr ((same k).trans (h0.trans z.symm))))
    rw [one,z] at h
    exact one_ne_zero h
  refine ⟨⟨fun _ => rfl, fun _ _ _ => rfl, ?_, ?_,
    fun E F wf _ _ ex => unique E F wf ex⟩, ⟨ack, ?_⟩, ?_, ?_, ?_⟩
  · intro E F
    constructor
    · rintro ⟨g,rfl⟩
      exact ⟨⟨g,by intro i j; simp [logicAct,g.left_inv]⟩⟩
    · rintro ⟨f⟩
      refine ⟨f.toPermNat,?_⟩
      funext i j
      exact (f.map_rel _ _).trans (by rw [f.right_inv,f.right_inv])
  · intro E wf ex f
    exact unique E E wf ex f ⟨permId,fun _ _ => rfl⟩
  · rintro g E ⟨wf,ex,k,hk⟩
    refine ⟨InvImage.wf g.invFun wf, ?_, g.toFun k, ?_⟩
    · intro x y h
      have e : g.invFun x = g.invFun y := by
        apply ex
        intro i
        simpa only [logicAct,g.left_inv] using h (g.toFun i)
      exact Function.LeftInverse.injective g.right_inv e
    · intro y
      simp only [logicAct,g.left_inv,hk]
  · intro X hx _
    exact ⟨fun j k E he hj hk => (hx E he).2.1 j k fun i => (hj i).trans (hk i).symm,
      fun E he => (hx E he).2.2, sw, no X hx⟩
  · intro μ h
    let a := μ.val IsCTMCode
    have m : qLe a (noSelfLoopUpTo a.den |> μ.val) := by
      apply μ.mono
      intro E _ he i _
      exact Bool.eq_false_iff.mpr (he.1.irrefl.irrefl i)
    have b := (le _ _).mp m
    have c := (le _ _).mp (h a.den)
    have d := (le _ _).mpr (b.trans c)
    change a.num * 2 ^ a.den ≤ 1 * a.den at d
    change a.num * 1 = 0 * a.den
    have lt : a.den < 2 ^ a.den := Nat.lt_two_pow_self
    by_cases hn : a.num = 0
    · simp [hn]
    have := Nat.mul_le_mul_right (2 ^ a.den) (Nat.one_le_iff_ne_zero.mpr hn)
    omega
  · let d := fun A : BinStruct → Prop => if A ackermannStruct then qOne else qZero
    have yes (A : BinStruct → Prop) (h : A ackermannStruct) : v (d A) = 1 := by
      rw [show d A = qOne from if_pos h, o]
    have neg (A : BinStruct → Prop) (h : ¬ A ackermannStruct) : v (d A) = 0 := by
      rw [show d A = qZero from if_neg h, z]
    have norm := (eq _ _).mpr ((yes IsCTMCode ack).trans o.symm)
    have existsD : ∃ μ : ProbMeasure IsCTMCode, μ.val = d := by
      refine ⟨⟨d,norm,?_,?_,?_⟩,rfl⟩
      · intro A B h
        rw [le]
        by_cases ha : A ackermannStruct
        · rw [yes A ha,yes B (h _ ack ha)]
        rw [neg A ha]
        unfold v
        positivity
      · intro n A h
        rw [eq,sum (fun i => d (A i))]
        by_cases he : ∃ i, i < n ∧ A i ackermannStruct
        · rw [yes (fun E => ∃ k, k < n ∧ A k E) he]
          obtain ⟨i,hi,hai⟩ := he
          rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi),yes (A i) hai]
          intro j hj ne
          exact neg _ fun ha => ne (h j i _ (Finset.mem_range.mp hj) hi ack ha hai)
        rw [neg (fun E => ∃ k, k < n ∧ A k E) he]
        exact (Finset.sum_eq_zero fun j hj => neg _ fun ha =>
          he ⟨j,Finset.mem_range.mp hj,ha⟩).symm
      · intro A cover h
        obtain ⟨i,hi⟩ := cover _ ack
        have bad := (eq _ _).mp (h i)
        rw [yes (A i) hi,z] at bad
        exact (one_ne_zero bad).elim
    obtain ⟨μ,hμ⟩ := existsD
    refine ⟨μ,?_,?_,no _ (fun _ h => h) μ⟩
    · rw [hμ,eq,yes (emptySetEvent 0) (show emptySetEvent 0 ackermannStruct from
        fun i => Nat.testBit_eq_false_of_lt (Nat.two_pow_pos i)),o]
    · have h : ¬ emptySetEvent 1 ackermannStruct := fun e => Bool.noConfusion (e 0)
      rw [hμ,eq,neg (emptySetEvent 1) h,z]
