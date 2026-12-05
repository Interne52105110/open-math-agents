import OMAStatements.S_mo_414650
import Mathlib

/-!
Every class has a representative whose first row has entries in 0, 1: multiply column j by
t j = -1 when the first entry of that column is negative. Such a matrix A is coded by its first row
(as booleans) and its other n rows (entries in Fin 3), with A = M e * t for the decoded matrix M e.
So the map sending a code e to the class of any A with A = M e * t (signs t) is onto the quotient;
two such A are related by a column sign change. The code set has 2^(n+1) * 3^(n(n+1)) elements.
-/

theorem OMA.solution : type_of% @OMA.S_mo_414650.main := by
  classical
  intro n
  rcases isEmpty_or_nonempty (Quot (@OMA.S_mo_414650.SignedPermutation (n + 1))) with hq | ⟨⟨q0⟩⟩
  · rw [@Nat.card_of_isEmpty _ hq]
    positivity
  · obtain ⟨g, enc, hge⟩ : ∃ (g : Fin 3 → ℚ) (enc : ℚ → Fin 3),
        ∀ x : ℚ, (x = -1 ∨ x = 0 ∨ x = 1) → g (enc x) = x := by
      refine ⟨![-1, 0, 1], fun x => if x = -1 then 0 else if x = 0 then 1 else 2, ?_⟩
      intro x hx
      rcases hx with rfl | rfl | rfl
      · norm_num
      · norm_num
      · norm_num
        rfl
    obtain ⟨M, hM0, hMs⟩ : ∃ M : (Fin (n + 1) → Bool) × (Fin n → Fin (n + 1) → Fin 3) →
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ,
        (∀ e j, M e 0 j = if e.1 j then 1 else 0) ∧
        (∀ e (i : Fin n) j, M e i.succ j = g (e.2 i j)) :=
      ⟨fun e i j => Fin.cases (motive := fun _ => ℚ) (if e.1 j then 1 else 0)
        (fun i' => g (e.2 i' j)) i, fun _ _ => rfl, fun _ _ _ => rfl⟩
    obtain ⟨P, hP⟩ : ∃ P : (Fin (n + 1) → Bool) × (Fin n → Fin (n + 1) → Fin 3) →
        OMA.S_mo_414650.OrthogonalTernary (n + 1) → (Fin (n + 1) → ℚ) → Prop,
        ∀ e A t, P e A t ↔ ((∀ j, t j = 1 ∨ t j = -1) ∧ ∀ i j, A.val i j = M e i j * t j) :=
      ⟨_, fun _ _ _ => Iff.rfl⟩
    obtain ⟨f, hf⟩ : ∃ f : (Fin (n + 1) → Bool) × (Fin n → Fin (n + 1) → Fin 3) →
        Quot (@OMA.S_mo_414650.SignedPermutation (n + 1)),
        ∀ e (h : ∃ A t, P e A t), f e = Quot.mk _ h.choose :=
      ⟨fun e => if h : ∃ A t, P e A t then Quot.mk _ h.choose else q0, fun _ h => dif_pos h⟩
    have hsurj : Function.Surjective f := by
      intro q
      refine Quot.ind (β := fun q => ∃ a, f a = q) (fun A => ?_) q
      obtain ⟨t, ht⟩ : ∃ t : Fin (n + 1) → ℚ, ∀ j, t j = if A.val 0 j < 0 then -1 else 1 :=
        ⟨_, fun _ => rfl⟩
      have htpm : ∀ j, t j = 1 ∨ t j = -1 := by
        intro j
        rw [ht j]
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      have htt : ∀ j, t j * t j = 1 := by
        intro j
        rcases htpm j with h | h <;> norm_num [h]
      obtain ⟨e, he1, he2⟩ : ∃ e : (Fin (n + 1) → Bool) × (Fin n → Fin (n + 1) → Fin 3),
          (∀ j, e.1 j = decide (A.val 0 j ≠ 0)) ∧ ∀ i j, e.2 i j = enc (A.val i.succ j * t j) :=
        ⟨(fun j => decide (A.val 0 j ≠ 0), fun i j => enc (A.val i.succ j * t j)),
          fun _ => rfl, fun _ _ => rfl⟩
      have hclaim : ∀ i j, A.val i j = M e i j * t j := by
        intro i j
        refine Fin.cases ?_ (fun i' => ?_) i
        · rw [hM0, he1, ht j]
          rcases A.property.1 0 j with h | h | h <;> norm_num [h]
        · rw [hMs, he2, hge _ ?_, mul_assoc, htt, mul_one]
          rcases A.property.1 i'.succ j with h | h | h <;> rcases htpm j with h' | h' <;>
            norm_num [h, h']
      have hex : ∃ A' t', P e A' t' := ⟨A, t, (hP e A t).2 ⟨htpm, hclaim⟩⟩
      refine ⟨e, ?_⟩
      rw [hf e hex]
      obtain ⟨t', ht'⟩ := hex.choose_spec
      rw [hP] at ht'
      have ht't' : ∀ j, t' j * t' j = 1 := by
        intro j
        rcases ht'.1 j with h | h <;> norm_num [h]
      apply Quot.sound
      refine ⟨1, 1, fun _ => 1, fun j => t' j * t j, fun _ => Or.inl rfl, ?_, ?_⟩
      · intro j
        rcases ht'.1 j with h | h <;> rcases htpm j with h' | h' <;> norm_num [h, h']
      · intro i j
        simp only [Equiv.Perm.one_apply]
        linear_combination hclaim i j - t' j * t j * ht'.2 i j - M e i j * t j * ht't' j
    refine (Nat.card_le_card_of_surjective f hsurj).trans (le_of_eq ?_)
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun]
    simp only [Nat.card_eq_fintype_card, Fintype.card_bool, Fintype.card_fin]
    rw [← pow_mul, mul_comm (n + 1) n]
