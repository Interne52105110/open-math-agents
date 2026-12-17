import OMAStatements.S_mo_142166
import Mathlib

/-!
Translate by the sum of the simple roots. In type A2, a nontrivial
relation has degree at least two. Consequently each of five distinct
degree-two characters with multiple factorizations requires a separate relation.
-/

open OMA.S_mo_142166 in
theorem OMA.solution : type_of% @OMA.S_mo_142166.main := by
  constructor
  · intro n m P b _ _ _
    let s := ∑ i : b.support, P.root i
    refine ⟨(s, 0), ⟨fun i => ⟨0, by simp⟩, fun w => ⟨fun _ => 1,
      fun _ => zero_le_one, by simp [s]⟩⟩, ?_⟩
    rintro ⟨x,y⟩
    simp only [InClosureInterior, InClosureMonoid, Prod.fst_sub, Prod.snd_sub, sub_zero]
    refine and_congr_right fun _ => forall_congr' fun w => ?_
    constructor
    · rintro ⟨c,h,e⟩
      refine ⟨fun i => c i - 1, fun i => by dsimp only; have := h i; omega, ?_⟩
      simp only [sub_smul, one_smul, Finset.sum_sub_distrib]
      rw [sub_right_comm, e]
    · rintro ⟨c,h,e⟩
      refine ⟨fun i => c i + 1, fun i => by dsimp only; have := h i; omega, ?_⟩
      simp only [add_smul, one_smul, Finset.sum_add_distrib, ← e, s]
      abel
  rintro ⟨r, hr, gen⟩
  let u := fun i : Fin 8 => Finsupp.single i (1 : ℕ)
  have cu (i) : characterA2 (u i) = generatorsA2 i := by
    rw [characterA2, show u i = Finsupp.single i 1 from rfl, Finsupp.weight_single, one_smul]
  have deg (x : ExponentA2) :
      (x.degree : ℤ) = characterA2 x 0 + characterA2 x 1 := by
    rw [characterA2, Finsupp.weight_eq_sum, Finsupp.degree_eq_sum, Finset.sum_apply,
      Finset.sum_apply, ← Finset.sum_add_distrib, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hi : generatorsA2 i 0 + generatorsA2 i 1 = 1 := by fin_cases i <;> rfl
    simp only [Pi.smul_apply, nsmul_eq_mul, ← mul_add, hi, mul_one]
  have same {x y : ExponentA2} (h : characterA2 x = characterA2 y) : x.degree = y.degree := by
    exact_mod_cast (show (x.degree : ℤ) = y.degree by rw [deg, deg, h])
  have unit (x : ExponentA2) (h : x.degree = 1) : ∃ i, x = u i := by
    have ne : x ≠ 0 := by intro e; simp [e] at h
    obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra! hh
      exact ne (Finsupp.ext hh)
    have e := Finsupp.sub_add_single_one_cancel hi
    have d := congrArg Finsupp.degree e
    rw [map_add, Finsupp.degree_single, h] at d
    have z := (Finsupp.degree_eq_zero_iff _).mp (Nat.add_right_cancel (show
      (x - Finsupp.single i 1).degree + 1 = 0 + 1 from d))
    rw [z, zero_add] at e
    exact ⟨i,e.symm⟩
  have large (i) (hne : (r i).1 ≠ (r i).2) : 2 ≤ (r i).1.degree := by
    have d := same (hr i)
    by_contra h
    apply hne
    by_cases hz : (r i).1.degree = 0
    · exact ((Finsupp.degree_eq_zero_iff _).mp hz).trans
        ((Finsupp.degree_eq_zero_iff _).mp (d.symm.trans hz)).symm
    obtain ⟨j,hj⟩ := unit (r i).1 (by omega)
    obtain ⟨k,hk⟩ := unit (r i).2 (by omega)
    have e := hr i
    rw [hj,hk,cu,cu] at e
    have inj : ∀ a b, generatorsA2 a 2 = generatorsA2 b 2 →
        generatorsA2 a 3 = generatorsA2 b 3 → generatorsA2 a 0 = generatorsA2 b 0 →
        generatorsA2 a 1 = generatorsA2 b 1 → a = b := by decide +kernel
    rw [hj,hk,inj j k (congrFun e _) (congrFun e _) (congrFun e _) (congrFun e _)]
  have force (a b : ExponentA2) (ha : a.degree = 2) (hne : a ≠ b)
      (he : characterA2 a = characterA2 b) : ∃ i, characterA2 a = characterA2 (r i).1 := by
    by_contra! no
    have fixed (x y) (h : RelationStepA2 r x y) : a = x ↔ a = y := by
      obtain ⟨i,c,rfl,rfl⟩ := h
      by_cases e : (r i).1 = (r i).2
      · rw [e]
      have l := large i e
      have d := same (hr i)
      constructor
      · intro hx
        rw [hx, map_add] at ha
        have z := (Finsupp.degree_eq_zero_iff c).mp (by omega)
        exact (no i (by rw [hx,z,add_zero])).elim
      · intro hy
        rw [hy, map_add] at ha
        have z := (Finsupp.degree_eq_zero_iff c).mp (by omega)
        exact (no i (by rw [hy,z,add_zero,hr])).elim
    have all (x y) (h : Relation.EqvGen (RelationStepA2 r) x y) : a = x ↔ a = y := by
      induction h with
      | rel x y h => exact fixed x y h
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih jk => exact ih.trans jk
    exact hne ((all a b (gen a b he)).mp rfl)
  let A : Fin 5 → Fin 8 := ![0,0,0,0,1]
  let B : Fin 5 → Fin 8 := ![1,2,3,7,2]
  let C : Fin 5 → Fin 8 := ![5,4,1,4,3]
  let D : Fin 5 → Fin 8 := ![6,6,4,5,6]
  let v := fun i => generatorsA2 (A i) + generatorsA2 (B i)
  have hits (i : Fin 5) : ∃ j, v i = characterA2 (r j).1 := by
    have eq : ∀ i k, v i k = (generatorsA2 (C i) + generatorsA2 (D i)) k := by
      unfold v A B C D
      decide +kernel
    have hn : ∀ i, A i ≠ C i ∧ A i ≠ D i := by unfold A C D; decide
    have h := force (u (A i) + u (B i)) (u (C i) + u (D i))
      (by simp [u]) (by
        intro e
        have h := DFunLike.congr_fun e (A i)
        simp [u, Finsupp.single_apply, (hn i).1.symm, (hn i).2.symm] at h)
      (by rw [map_add,map_add,cu,cu,cu,cu]; exact funext (eq i))
    rw [map_add,cu,cu] at h
    exact h
  choose j hj using hits
  have inj : Function.Injective j := by
    intro x y e
    have h : v x = v y := by rw [hj,hj y,e]
    have sep : ∀ x y, v x 0 = v y 0 → v x 2 = v y 2 → v x 3 = v y 3 → x = y := by
      unfold v A B
      decide +kernel
    exact sep x y (congrFun h _) (congrFun h _) (congrFun h _)
  have bad := Fintype.card_le_of_injective j inj
  norm_num at bad
