import OMAStatements.S_mo_471756
import Mathlib

/-!
The off-diagonal entries and diagonal difference give three coordinates
modulo scalar matrices. Commutation forces these triples to be proportional
when the first triple is nonzero. Count the two kinds of fibers separately.
-/

theorem OMA.solution : type_of% @OMA.S_mo_471756.main := by
  classical
  intro F _ _
  let M := Matrix (Fin 2) (Fin 2) F
  let q := Fintype.card F
  let v : M → Fin 3 → F := fun A => ![A 0 1, A 1 0, A 0 0 - A 1 1]
  have uniq (A B : M) (h : ∀ i, v A i = v B i) (e : A 0 0 = B 0 0) : A = B := by
    have d : A 0 0 - A 1 1 = B 0 0 - B 1 1 := h 2
    rw [e] at d
    ext i j
    fin_cases i <;> fin_cases j
    · exact e
    · exact h 0
    · exact h 1
    · exact sub_right_inj.mp d
  let S : M → Prop := fun A => ∃ t : F, A = t • (1 : M)
  have cs : Fintype.card {A // S A} = q := by
    let f : F → {A // S A} := fun t => ⟨t • (1 : M), t, rfl⟩
    refine (Fintype.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)).symm
    · intro a b h
      have e := congrArg (fun A : {A // S A} => A.val 0 0) h
      simpa [f, M] using e
    · rintro ⟨A, t, rfl⟩
      exact ⟨t, rfl⟩
  have cm : Fintype.card M = q ^ 4 := by
    let e : M ≃ (Fin 2 → Fin 2 → F) := Equiv.refl _
    rw [Fintype.card_congr e, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      ← pow_mul]
  let C := fun A : M => {B : M // A * B = B * A}
  have nonsc (A : M) (ha : ¬ S A) : Fintype.card (C A) = q ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i, v A i ≠ 0 := by
      by_contra! h
      refine ha ⟨A 0 0, uniq _ _ (fun j => ?_) ?_⟩
      · rw [h]
        fin_cases j <;> simp [v, M]
      · simp [M]
    let f : F × F → C A := fun p => ⟨p.1 • A + p.2 • (1 : M), by
      rw [mul_add, add_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
        smul_mul_assoc, mul_one, one_mul]⟩
    have vf (p : F × F) (j : Fin 3) : v (f p).val j = p.1 * v A j := by
      fin_cases j <;> simp [v, f, M, mul_sub]
    have bij : Function.Bijective f := by
      constructor
      · rintro ⟨a,b⟩ ⟨c,d⟩ h
        have e := congrArg (fun B : C A => v B.val i) h
        change v (f (a,b)).val i = v (f (c,d)).val i at e
        rw [vf, vf] at e
        have ac : a = c := mul_right_cancel₀ hi e
        subst c
        have g := congrArg (fun B : C A => B.val 0 0) h
        simp [f, M] at g
        exact Prod.ext rfl g
      · rintro ⟨B,h⟩
        have cross (k j : Fin 3) : v A k * v B j = v B k * v A j := by
          have h₀ := congrArg (fun X : M => X 0 0) h
          have h₁ := congrArg (fun X : M => X 0 1) h
          have h₂ := congrArg (fun X : M => X 1 0) h
          change (A * B) 0 0 = (B * A) 0 0 at h₀
          change (A * B) 0 1 = (B * A) 0 1 at h₁
          change (A * B) 1 0 = (B * A) 1 0 at h₂
          simp only [M, Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁ h₂
          fin_cases k <;> fin_cases j <;> dsimp [v]
          · exact mul_comm _ _
          · linear_combination h₀
          · linear_combination -h₁
          · linear_combination -h₀
          · exact mul_comm _ _
          · linear_combination h₂
          · linear_combination h₁
          · linear_combination -h₂
          · exact mul_comm _ _
        let t := v B i / v A i
        refine ⟨(t, B 0 0 - t * A 0 0), Subtype.ext (uniq _ B (fun j => ?_) ?_)⟩
        · rw [vf]
          change v B i / v A i * v A j = v B j
          rw [div_mul_eq_mul_div, div_eq_iff hi, ← cross, mul_comm]
        · simp [f, M]
    rw [← Fintype.card_congr (Equiv.ofBijective f bij), Fintype.card_prod, sq]
  have sc (A : M) (h : S A) : Fintype.card (C A) = q ^ 4 := by
    obtain ⟨t,rfl⟩ := h
    exact (Fintype.card_congr (Equiv.subtypeUnivEquiv (fun B : M => by
      rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]))).trans cm
  have total : Fintype.card {A // S A} + Fintype.card {A // ¬ S A} = q ^ 4 := by
    rw [← Fintype.card_sum, Fintype.card_congr (Equiv.sumCompl S), cm]
  rw [cs] at total
  rw [Nat.card_eq_fintype_card, Fintype.card_congr
    (Equiv.subtypeProdEquivSigmaSubtype (fun A B : M => A * B = B * A)), Fintype.card_sigma]
  change ∑ A : M, Fintype.card (C A) = q ^ 6 + q ^ 5 - q ^ 3
  rw [← Fintype.sum_subtype_add_sum_subtype S]
  have hs (A : {A // S A}) := sc A.val A.property
  have hn (A : {A // ¬ S A}) := nonsc A.val A.property
  simp only [hs, hn, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, cs]
  apply Eq.symm
  apply Nat.sub_eq_of_eq_add
  calc
    q ^ 6 + q ^ 5 = q * q ^ 4 + q ^ 4 * q ^ 2 := by ring
    _ = _ := by linear_combination (norm := ring) q ^ 2 * total.symm
