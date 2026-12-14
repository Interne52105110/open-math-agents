import OMAStatements.S_mo_456214
import Mathlib

/-!
Inversion identifies the two finite support conventions. Bound the support
by the union of translates over the finite boundary lists. For the integer
example the differential is a first difference, so cycles are constant.
-/

open OMA.S_mo_456214 in
theorem OMA.solution : type_of% @OMA.S_mo_456214.main := by
  classical
  have inv (G : GroupData) (x y : G.Carrier) :
      G.inv (G.mul x y) = G.mul (G.inv y) (G.inv x) := by
    calc
      _ = G.mul (G.inv (G.mul x y)) (G.mul (G.mul x y) (G.mul (G.inv y) (G.inv x))) := by
        rw [G.mul_assoc x y, ← G.mul_assoc y, G.mul_inv, G.one_mul, G.mul_inv, G.mul_one]
      _ = _ := by rw [← G.mul_assoc, G.inv_mul, G.one_mul]
  have ii (G : GroupData) (x : G.Carrier) : G.inv (G.inv x) = x := by
    calc
      _ = G.mul (G.inv (G.inv x)) (G.mul (G.inv x) x) := by rw [G.inv_mul, G.mul_one]
      _ = _ := by rw [← G.mul_assoc, G.inv_mul, G.one_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro G A X n
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro φ
      choose S hS using fun i => (show ∃ S : List G.Carrier, ∀ h, h ∉ S → (φ i).val h = A.zero from (φ i).property)
      refine ⟨((List.finRange (X.rk n)).flatMap S).map G.inv, ?_⟩
      intro h i hh
      apply hS i
      intro hi
      exact hh (List.mem_map.mpr ⟨G.inv h, List.mem_flatMap.mpr ⟨i, by simp, hi⟩, ii G h⟩)
    · intro φ ψ e i h
      simpa [psiMap, ii] using e (G.inv h) i
    · rintro Φ ⟨S, hS⟩
      have hf (i : Fin (X.rk n)) : HasFinSupp G A (fun h => Φ (G.inv h) i) := by
        refine ⟨S.map G.inv, fun h hh => hS _ i ?_⟩
        intro hi
        exact hh (List.mem_map.mpr ⟨G.inv h, hi, ii G h⟩)
      exact ⟨fun i => ⟨_, hf i⟩, fun h i => congrArg (fun t => Φ t i) (ii G h)⟩
    · intro φ j
      choose S hS using fun i => (show ∃ S : List G.Carrier, ∀ h, h ∉ S → (φ i).val h = A.zero from (φ i).property)
      refine ⟨(List.finRange (X.rk n)).flatMap (fun i =>
        (X.bdry n j i).flatMap (fun gm => (S i).map (G.mul gm.1))), ?_⟩
      intro h hh
      have nz (k : ℕ) : abNsmul A k A.zero = A.zero := by
        induction k with
        | zero => rfl
        | succ k ih => rw [abNsmul, ih, A.zero_add]
      have zz (k : ℤ) : abZsmul A k A.zero = A.zero := by
        cases k with
        | ofNat k => exact nz k
        | negSucc k =>
          rw [abZsmul, nz]
          exact (A.zero_add _).symm.trans (A.add_neg _)
      have fl (m : ℕ) (f : Fin m → A.Carrier) (hf : ∀ i, f i = A.zero) :
          abFinSum A f = A.zero := by
        induction m with
        | zero => rfl
        | succ m ih => rw [abFinSum, hf, A.zero_add]; exact ih _ (fun i => hf i.succ)
      have ll (l : List (G.Carrier × ℤ)) (f : G.Carrier × ℤ → A.Carrier)
          (hf : ∀ t ∈ l, f t = A.zero) : abListSum A (l.map f) = A.zero := by
        induction l with
        | nil => rfl
        | cons a l ih =>
          rw [List.map_cons, abListSum, hf a (by simp), A.zero_add]
          exact ih (fun t ht => hf t (by simp [ht]))
      unfold homIndCobdry
      apply fl
      intro i
      apply ll
      intro t ht
      dsimp [indLeftAct]
      rw [hS i _ ?_, zz]
      intro hm
      apply hh
      exact List.mem_flatMap.mpr ⟨i, by simp, List.mem_flatMap.mpr ⟨t, ht,
        List.mem_map.mpr ⟨_, hm, by rw [← G.mul_assoc, G.mul_inv, G.one_mul]⟩⟩⟩
    · intro φ h j
      simp only [cellCobdry, psiMap, homIndCobdry, indLeftAct, inv]
  · intro G A X n
    refine ⟨?_, fun _ _ e i h => e h i, fun c => ⟨fun i h => c h i, fun _ _ => rfl⟩,
      fun _ _ _ => rfl⟩
    intro f a b h
    simp only [coindRightAct, inv, G.mul_assoc]
  · let G : GroupData := ⟨ℤ, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_zero,
      add_neg_cancel, neg_add_cancel⟩
    let A : AbData := ⟨ℤ, 0, (· + ·), Neg.neg, add_assoc, zero_add, add_comm, add_neg_cancel⟩
    let X : FreeCocompactComplex G :=
      ⟨fun n => if n < 2 then 1 else 0, fun _ _ _ => [((1 : ℤ), 1), ((0 : ℤ), -1)]⟩
    have vanish (f : ℤ → ℤ) (S : List ℤ) (hs : ∀ h, h ∉ S → f h = 0)
        (he : ∀ h, f (h+1) = f h) (h : ℤ) : f h = 0 := by
      obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset S.toFinset
      have eq (a : ℤ) (m : ℕ) : f (a + m) = f a := by
        induction m with
        | zero => simp
        | succ m ih => rw [Nat.cast_succ, ← add_assoc, he, ih]
      have ez := hs k (by simpa using hk)
      rcases le_total h k with l | l
      · have e := eq h (k-h).toNat
        rw [show h + ((k-h).toNat : ℤ) = k by omega] at e
        exact e.symm.trans ez
      · have e := eq k (h-k).toNat
        rw [show k + ((h-k).toNat : ℤ) = h by omega] at e
        exact e.trans ez
    refine ⟨G, rfl, A, rfl, X, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · exact ⟨fun _ => (1 : ℤ), fun _ => rfl, ⟨0, by decide⟩, (show (1 : ℤ) ≠ 0 from one_ne_zero)⟩
    · rintro Φ ⟨S, hs⟩ he h i
      change ℤ → Fin 1 → ℤ at Φ
      change Fin 1 at i
      have ei : i = 0 := Subsingleton.elim _ _
      subst i
      refine vanish (fun t => Φ t ⟨0, by decide⟩) S (fun t => hs t ⟨0, by decide⟩) ?_ h
      intro t
      have e := he t ⟨0, by decide⟩
      change (Φ (t+1) ⟨0, by decide⟩ + (0 : ℤ)) +
        (-(Φ (t+0) ⟨0, by decide⟩ + (0 : ℤ)) + 0) + 0 = (0 : ℤ) at e
      simpa [add_neg_eq_zero] using e
    · exact ⟨fun _ _ => (1 : ℤ), fun _ _ => rfl, (0 : ℤ), ⟨0, by decide⟩, (show (1 : ℤ) ≠ 0 from one_ne_zero)⟩
    · rintro c ⟨S, hs⟩ he h j
      change ℤ → Fin 1 → ℤ at c
      change Fin 1 at j
      have ej : j = 0 := Subsingleton.elim _ _
      subst j
      refine vanish (fun t => c t ⟨0, by decide⟩) S (fun t => hs t ⟨0, by decide⟩) ?_ h
      intro t
      have e := he (t+1 : ℤ) ⟨0, by decide⟩
      change (c (t+1 + -1) ⟨0, by decide⟩ + (0 : ℤ)) +
        (-(c (t+1 + -0) ⟨0, by decide⟩ + (0 : ℤ)) + 0) + 0 = (0 : ℤ) at e
      symm
      simpa [add_neg_eq_zero] using e
