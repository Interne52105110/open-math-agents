import OMAStatements.S_mo_355859
import Mathlib

/-!
Substitution preserves evaluation. Prove completeness by induction on the logical
depth, which is unchanged by substitution, and soundness by proof induction.
-/

open OMA.S_mo_355859 in
theorem OMA.solution : type_of% @OMA.S_mo_355859.main := by
  have ren {m n : ℕ} (f : Fin m → Fin n) (e : Fin n → ℕ) (t : ArithTerm m) :
      evalTerm e (renameTerm f t) = evalTerm (e ∘ f) t := by
    induction t <;> simp_all [renameTerm, evalTerm]
  have sub {m n : ℕ} (s : Fin m → ArithTerm n) (e : Fin n → ℕ) (t : ArithTerm m) :
      evalTerm e (substTerm s t) = evalTerm (fun i => evalTerm e (s i)) t := by
    induction t <;> simp_all [substTerm, evalTerm]
  have lift {m n : ℕ} (s : Fin m → ArithTerm n) (e : Fin n → ℕ) (k : ℕ) :
      (fun i => evalTerm (Fin.cases k e) (liftSubst s i)) =
        (Fin.cases k (fun i => evalTerm e (s i)) : Fin (m+1) → ℕ) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [liftSubst, evalTerm]
    | succ i =>
      have he : (Fin.cases k e : Fin (n+1) → ℕ) ∘ Fin.succ = e := by
        funext j
        simp
      simp [liftSubst, ren, he]
  have ev {m n : ℕ} (p : ArithForm m) (s : Fin m → ArithTerm n) (e : Fin n → ℕ) :
      evalForm e (substForm s p) ↔ evalForm (fun i => evalTerm e (s i)) p := by
    induction p generalizing n with
    | eq | neq => simp [substForm, evalForm, sub]
    | and p q hp hq | or p q hp hq => simp [substForm, evalForm, hp, hq]
    | all p hp | ex p hp => simp [substForm, evalForm, hp, lift]
  have num (k : ℕ) : evalTerm Fin.elim0 (numeral (n := 0) k) = k := by
    induction k <;> simp_all [numeral, evalTerm]
  have inst (k : ℕ) (p : ArithForm 1) :
      evalForm Fin.elim0 (inst0 k p) ↔ evalForm (Fin.cases k Fin.elim0) p := by
    rw [inst0, ev]
    have h : (fun _ : Fin 1 => evalTerm Fin.elim0 (numeral (n := 0) k)) =
        (Fin.cases k Fin.elim0 : Fin 1 → ℕ) := by
      funext i
      fin_cases i
      exact num k
    rw [h]
  intro p
  constructor
  · intro hp
    induction hp with
    | eq_true _ _ h | neq_true _ _ h => exact h
    | and_intro _ _ ha hb => exact And.intro ha hb
    | or_left _ ha => exact Or.inl ha
    | or_right _ hb => exact Or.inr hb
    | ex_intro k _ ih => exact Exists.intro k ((inst k _).mp ih)
    | omega_rule _ ih => exact fun k => (inst k _).mp (ih k)
  · let depth : {n : ℕ} → ArithForm n → ℕ :=
      fun {_} q => ArithForm.rec (motive := fun _ _ => ℕ)
        (fun _ _ => 0) (fun _ _ => 0) (fun _ _ a b => a+b+1)
        (fun _ _ a b => a+b+1) (fun _ a => a+1) (fun _ a => a+1) q
    have ds {m n : ℕ} (q : ArithForm m) (s : Fin m → ArithTerm n) :
        depth (substForm s q) = depth q := by
      induction q generalizing n with
      | eq | neq => rfl
      | and a b ha hb | or a b ha hb =>
        change depth (substForm s a) + depth (substForm s b) + 1 = depth a + depth b + 1
        rw [ha, hb]
      | all a ha | ex a ha =>
        change depth (substForm (liftSubst s) a) + 1 = depth a + 1
        rw [ha]
    suffices ∀ l : ℕ, ∀ q : ArithForm 0, depth q < l →
        evalForm Fin.elim0 q → OmegaProof q from this _ p (Nat.lt_succ_self _)
    intro l
    induction l with
    | zero => intro q h; omega
    | succ l ih =>
      intro q h he
      cases q with
      | eq => exact .eq_true _ _ he
      | neq => exact .neq_true _ _ he
      | and a b =>
        change depth a + depth b + 1 < l + 1 at h
        exact .and_intro (ih a (by omega) he.1) (ih b (by omega) he.2)
      | or a b =>
        change depth a + depth b + 1 < l + 1 at h
        cases he with
        | inl ha => exact .or_left (ih a (by omega) ha)
        | inr hb => exact .or_right (ih b (by omega) hb)
      | all a =>
        change depth a + 1 < l + 1 at h
        exact .omega_rule fun k => ih (inst0 k a) (by rw [inst0, ds]; omega) ((inst k a).mpr (he k))
      | ex a =>
        change depth a + 1 < l + 1 at h
        obtain ⟨k, hk⟩ := he
        exact .ex_intro k (ih (inst0 k a) (by rw [inst0, ds]; omega) ((inst k a).mpr hk))
