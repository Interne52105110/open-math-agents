import OMAStatements.S_mo_349763
import Mathlib

/-!
Restrict projective equalities to each coordinate block. Generate the fiber product
by decomposing each pair into a diagonal and a difference. Apply degree to a relation
to determine the ratio of its coefficients.
-/

open OMA.S_mo_349763 in
theorem OMA.solution : type_of% @OMA.S_mo_349763.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K _ M r f h
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rintro x ⟨i,hi⟩
      exact ⟨⟨Fin.castAdd r i, by simpa using hi⟩, ⟨Fin.castAdd r i, by simpa using hi⟩⟩
    · rintro x y ⟨u,hxy⟩
      have e : x = fun i => (u : K) * y i := funext hxy
      subst x
      refine ⟨⟨u, ?_⟩, ⟨u, ?_⟩⟩
      · intro i
        cases i using Fin.addCases <;> simp [h]
      · intro i
        cases i using Fin.addCases <;> simp
    · rintro x y ⟨u,hu⟩
      exact ⟨u, fun i => by simpa using hu (Fin.castAdd r i)⟩
    · rintro x y ⟨u,hu⟩
      exact ⟨u, fun i => by simpa using hu (Fin.castAdd r i)⟩
    · intro x y
      constructor
      · rintro ⟨u,hu⟩
        exact ⟨⟨u, fun i => by simpa using hu (Fin.castAdd r i)⟩,
          fun j => by simpa using hu (Fin.natAdd (M+1) j)⟩
      · rintro ⟨⟨u,hu⟩,hf⟩
        refine ⟨u, ?_⟩
        intro i
        cases i using Fin.addCases
        · simp [hu]
        · simp [hf]
  · intro R _ J r f hj P
    let S := Subring.closure
      (Set.range (fun a : R => (a,a)) ∪ Set.range (fun j => (f j, (0 : R))))
    have diag (a : R) : (a,a) ∈ S := Subring.subset_closure (.inl ⟨a,rfl⟩)
    have gen (j : Fin r) : (f j,0) ∈ S := Subring.subset_closure (.inr ⟨j,rfl⟩)
    have fold (c : Fin r → R) (l : List (Fin r)) (a : R) (hl : l.Nodup) :
        l.foldl (fun x j => x + c j * f j) a = a + ∑ j ∈ l.toFinset, c j * f j := by
      induction l generalizing a with
      | nil => simp
      | cons j l ih =>
        obtain ⟨hn,ht⟩ := List.nodup_cons.mp hl
        simp [ih _ ht, hn, add_assoc]
    refine ⟨le_antisymm ?_ ?_, ?_, ?_⟩
    · rintro ⟨x,y⟩ h
      obtain ⟨c,hc⟩ := (hj (x-y)).mp (Ideal.Quotient.eq.mp h)
      have mem (l : List (Fin r)) (a : R) (ha : (a,0) ∈ S) :
          (l.foldl (fun x j => x + c j * f j) a,0) ∈ S := by
        induction l generalizing a with
        | nil => exact ha
        | cons j l ih =>
          apply ih
          simpa using S.add_mem ha (S.mul_mem (diag (c j)) (gen j))
      have ht := mem (List.finRange r) 0 S.zero_mem
      rw [hc] at ht
      change (x,y) ∈ S
      simpa using S.add_mem ht (diag y)
    · apply Subring.closure_le.mpr
      rintro _ (⟨a,rfl⟩ | ⟨j,rfl⟩)
      · rfl
      · change Ideal.Quotient.mk J (f j) = Ideal.Quotient.mk J 0
        rw [map_zero, Ideal.Quotient.eq_zero_iff_mem, hj]
        refine ⟨fun i => if i = j then 1 else 0, ?_⟩
        rw [fold _ _ _ (List.nodup_finRange r)]
        simp
    · intro T _ a b h
      refine ⟨(a.prod b).codRestrict P (fun t => DFunLike.congr_fun h t),
        fun _ => ⟨rfl,rfl⟩, ?_⟩
      intro g hg
      exact RingHom.ext fun t => Subtype.ext (Prod.ext (hg t).1 (hg t).2)
    · intro T _ I φ h
      refine ⟨fun p => ⟨(φ p.val.1, φ p.val.2), ?_⟩, fun _ => rfl⟩
      apply Ideal.Quotient.eq.mpr
      change φ p.val.1 - φ p.val.2 ∈ J
      rw [← map_sub]
      exact h _ (Ideal.Quotient.eq.mp p.property)
  · intro A _ d x y m n hm hn hx hy
    constructor
    · rw [map_sub, map_nsmul, map_nsmul, hx, hy]
      simp [mul_comm]
    constructor
    · rintro ⟨a,b,ha,_,e⟩
      have eq := congrArg d e
      rw [map_nsmul, map_nsmul, hx, hy, nsmul_eq_mul, nsmul_eq_mul] at eq
      change (a : ℤ) * (m : ℤ) = (b : ℤ) * (n : ℤ) at eq
      have ab : a * m = b * n := by exact_mod_cast eq
      refine ⟨a, ha, ?_⟩
      rw [smul_sub, sub_eq_zero, smul_smul, smul_smul, ab, mul_comm a n,
        mul_comm b n, ← smul_smul, ← smul_smul, e]
    · rintro ⟨a,ha,e⟩
      rw [smul_sub, sub_eq_zero, smul_smul, smul_smul] at e
      exact ⟨_, _, Nat.mul_pos ha hn, Nat.mul_pos ha hm, e⟩
