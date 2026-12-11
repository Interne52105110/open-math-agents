import OMAStatements.S_mo_414239
import Mathlib

/-!
All four parts are finite matrix computations in SL_2(Z) plus two inductions:
the evaluation map and the abelianisation character (mod 12) are multiplicative
on words and respect the defining relations, and the character of the word of a
Kodaira fibre is its Euler number mod 12.
-/

open OMA.S_mo_414239 in
theorem OMA.solution : type_of% @OMA.S_mo_414239.main := by
  unfold Part1 Part2 Part3 Part4
  have h1a : ∀ F : KodairaFiber, IsSL2 (kodairaMonodromy F) := by
    intro F
    rcases F with f | n | n
    · cases f <;> simp [IsSL2, matDet, kodairaMonodromy]
    · simp [IsSL2, matDet, kodairaMonodromy]
    · simp [IsSL2, matDet, kodairaMonodromy]
  have h1b : ∀ P M₁ M₂ : Mat2, IsSL2 P → matMul P M₁ = matMul M₂ P →
      matTrace M₁ = matTrace M₂ := by
    intro P M₁ M₂ hP hPM
    obtain ⟨a, b, c, d⟩ := P
    obtain ⟨p, q, r, s⟩ := M₁
    obtain ⟨p', q', r', s'⟩ := M₂
    have hdet : a * d - b * c = 1 := hP
    have e1 : a * p + b * r = p' * a + q' * c := congrArg Mat2.a hPM
    have e2 : a * q + b * s = p' * b + q' * d := congrArg Mat2.b hPM
    have e3 : c * p + d * r = r' * a + s' * c := congrArg Mat2.c hPM
    have e4 : c * q + d * s = r' * b + s' * d := congrArg Mat2.d hPM
    show p + s = p' + s'
    linear_combination (p' + s' - p - s) * hdet + d * e1 - b * e3 - c * e2 + a * e4
  have h1c : ∀ f : IsotrivialFiber,
      matPow (kodairaMonodromy (.iso f)) (isoOrder f) = matId ∧
      (∀ k : Nat, 0 < k → k < isoOrder f → matPow (kodairaMonodromy (.iso f)) k ≠ matId) ∧
      matTrace (kodairaMonodromy (.iso f)) ≠ 2 ∧
      ¬ ConjugateInSL2 (kodairaMonodromy (.iso f)) matId := by
    intro f
    have hb : ∀ k < 7, 0 < k → k < isoOrder f →
        matPow (kodairaMonodromy (.iso f)) k ≠ matId := by
      cases f <;> decide
    have ho : isoOrder f ≤ 7 := by cases f <;> decide
    refine ⟨by cases f <;> decide, fun k h1 h2 => hb k (lt_of_lt_of_le h2 ho) h1 h2,
      by cases f <;> decide, ?_⟩
    rintro ⟨P, hP, hPM⟩
    have ht := h1b P _ _ hP hPM
    revert ht
    cases f <;> decide
  have h2 : ∀ f : IsotrivialFiber,
      matMul (kodairaMonodromy (.iso f)) (kodairaMonodromy (.iso (isoDual f))) = matId ∧
      kodairaEuler (.iso f) + kodairaEuler (.iso (isoDual f)) = 12 ∧
      (∀ g : IsotrivialFiber,
        matMul (kodairaMonodromy (.iso f)) (kodairaMonodromy (.iso g)) = matId →
        g = isoDual f) := by
    intro f
    refine ⟨by cases f <;> decide, by cases f <;> decide, ?_⟩
    intro g
    cases f <;> cases g <;> decide
  have hassoc : ∀ A B C : Mat2, matMul (matMul A B) C = matMul A (matMul B C) := by
    intro A B C
    simp only [matMul, Mat2.mk.injEq]
    refine ⟨by ring, by ring, by ring, by ring⟩
  have hid : ∀ A : Mat2, matMul matId A = A := by
    intro A
    cases A
    simp [matMul, matId]
  have happ : ∀ u v : SL2Word, evalWord (u ++ v) = matMul (evalWord u) (evalWord v) := by
    intro u v
    induction u with
    | nil => simp [evalWord, hid]
    | cons g gs ih => simp [evalWord, ih, hassoc]
  have happA : ∀ u v : SL2Word, abelWord (u ++ v) = abelWord u + abelWord v := by
    intro u v
    induction u with
    | nil => simp only [List.nil_append, abelWord, zero_add]
    | cons g gs ih =>
      simp only [List.cons_append, abelWord, ih]
      ring
  have h3a : ∀ w₁ w₂ : SL2Word, SL2Rel w₁ w₂ → evalWord w₁ = evalWord w₂ := by
    intro w₁ w₂ h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | append _ _ ih1 ih2 => rw [happ, happ, ih1, ih2]
    | cancel_S => decide
    | cancel_SInv => decide
    | cancel_T => decide
    | cancel_TInv => decide
    | rel_S4 => decide
    | rel_S2_ST3 => decide
  have h3b : ∀ w₁ w₂ : SL2Word, SL2Rel w₁ w₂ → (abelWord w₁) % 12 = (abelWord w₂) % 12 := by
    intro w₁ w₂ h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | append _ _ ih1 ih2 =>
      rw [happA, happA]
      exact Int.ModEq.add ih1 ih2
    | cancel_S => decide
    | cancel_SInv => decide
    | cancel_T => decide
    | cancel_TInv => decide
    | rel_S4 => decide
    | rel_S2_ST3 => decide
  have hinv : ∀ u : SL2Word, (abelWord u + abelWord (invWord u)) % 12 = 0 := by
    intro u
    induction u with
    | nil => decide
    | cons g gs ih =>
      have hg : abelGen g + abelGen (invGen g) = 12 := by cases g <;> rfl
      simp only [invWord, abelWord, happA]
      omega
  have h3c : ∀ u w : SL2Word, (abelWord (u ++ w ++ invWord u)) % 12 = (abelWord w) % 12 := by
    intro u w
    rw [happA, happA]
    have := hinv u
    omega
  have hT : ∀ n : Nat, evalWord (List.replicate n SL2Gen.T) = ⟨1, (n : Int), 0, 1⟩ := by
    intro n
    induction n with
    | zero => simp [evalWord, matId]
    | succ n ih =>
      rw [List.replicate_succ]
      simp [evalWord, ih, evalGen, matT, matMul]
  have hA : ∀ n : Nat, abelWord (List.replicate n SL2Gen.T) = (n : Int) := by
    intro n
    induction n with
    | zero => simp [abelWord]
    | succ n ih =>
      rw [List.replicate_succ]
      simp only [abelWord, abelGen, ih]
      omega
  have h4 : ∀ F : KodairaFiber,
      evalWord (kodairaWord F) = kodairaMonodromy F ∧
      (kodairaEuler F : Int) % 12 = (abelWord (kodairaWord F)) % 12 := by
    intro F
    rcases F with f | n | n
    · cases f <;> exact ⟨by decide, by decide⟩
    · refine ⟨hT n, ?_⟩
      show ((n : Nat) : Int) % 12 = abelWord (List.replicate n SL2Gen.T) % 12
      rw [hA n]
    · constructor
      · show evalWord ([SL2Gen.S, SL2Gen.S] ++ List.replicate n SL2Gen.T) =
          ⟨-1, -(n : Int), 0, -1⟩
        rw [happ, hT]
        show matMul (matMul matS (matMul matS matId)) ⟨1, (n : Int), 0, 1⟩ =
          ⟨-1, -(n : Int), 0, -1⟩
        simp [matMul, matS, matId]
      · show ((n + 6 : Nat) : Int) % 12 =
          abelWord ([SL2Gen.S, SL2Gen.S] ++ List.replicate n SL2Gen.T) % 12
        rw [happA, hA]
        have h18 : abelWord [SL2Gen.S, SL2Gen.S] = 18 := by decide
        rw [h18]
        omega
  have hsum : ∀ fs : List KodairaFiber, abelWord (fs.flatMap kodairaWord) % 12 =
      ((listNatSum (fs.map kodairaEuler) : Nat) : Int) % 12 := by
    intro fs
    induction fs with
    | nil => simp [abelWord, listNatSum]
    | cons F fs ih =>
      have h := (h4 F).2
      rw [List.flatMap_cons, happA, List.map_cons]
      show (abelWord (kodairaWord F) + abelWord (fs.flatMap kodairaWord)) % 12 =
        ((kodairaEuler F + listNatSum (fs.map kodairaEuler) : Nat) : Int) % 12
      push_cast
      omega
  have h5 : ∀ fs : List KodairaFiber, SL2Rel (fs.flatMap kodairaWord) [] →
      12 ∣ listNatSum (fs.map kodairaEuler) := by
    intro fs h
    have h2' := h3b _ _ h
    rw [hsum] at h2'
    have h0 : ((listNatSum (fs.map kodairaEuler) : Nat) : Int) % 12 = 0 := h2'
    omega
  have h4a : ∀ i : Fin 5,
      2 * (i.1 + 1) = kodairaEuler (.iso (j0Fiber i)) ∧
      12 - 2 * (i.1 + 1) = kodairaEuler (.iso (isoDual (j0Fiber i))) ∧
      2 * (i.1 + 1) + (12 - 2 * (i.1 + 1)) = 12 := by
    intro i
    fin_cases i <;> exact ⟨rfl, rfl, rfl⟩
  have h4b : ∀ i : Fin 3,
      3 * (i.1 + 1) = kodairaEuler (.iso (j1728Fiber i)) ∧
      12 - 3 * (i.1 + 1) = kodairaEuler (.iso (isoDual (j1728Fiber i))) ∧
      3 * (i.1 + 1) + (12 - 3 * (i.1 + 1)) = 12 := by
    intro i
    fin_cases i <;> exact ⟨rfl, rfl, rfl⟩
  have h4c : ∀ f : IsotrivialFiber, ¬ (12 ∣ kodairaEuler (.iso f)) := by
    intro f
    cases f <;> decide
  exact ⟨⟨h1a, h1b, h1c⟩, h2, ⟨h3a, h3b, h3c, h4, h5⟩, ⟨h4a, h4b, h4c⟩⟩
