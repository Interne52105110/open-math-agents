import OMAStatements.S_mo_56728
import Mathlib

/-!
Induct on formulas to bound the unary indices needed for interpretation.
Encode edges with pair vertices and unary predicates with a shared countdown
chain. Decode on the looped vertices and obtain validity by negation.
-/

open OMA.S_mo_56728 in
theorem OMA.solution : type_of% @OMA.S_mo_56728.main := by
  classical
  let tail {B : Type} (R : B → B → Prop) : ℕ → B → Prop :=
    Nat.rec (motive := fun _ => B → Prop) (fun x => ¬ R x x ∧ ¬ ∃ y, R x y)
      (fun _ prev x => ∃ y, ¬ R y y ∧ R x y ∧ prev y)
  have ht {B : Type} (R : B → B → Prop) (n : ℕ) (u v : Fin 3) (hu : u ≠ v)
      (ρ : Fin 3 → B) : evalBin R ρ (tailFormula n u v) ↔ tail R n (ρ u) := by
    induction n generalizing u v ρ with
    | zero => simp [tailFormula, evalBin, hu, tail]
    | succ n ih =>
      simp only [tailFormula, evalBin, Function.update_self, Function.update_of_ne hu,
        ih v u hu.symm]
      rfl
  have tr (φ : FO3BinUn) : ∃ N : ℕ, ∀ {A B : Type} (E : A → A → Prop)
      (P : ℕ → A → Prop) (R : B → B → Prop) (e : A → B),
      (∀ y, R y y ↔ ∃ x, e x = y) →
      (∀ x y, E x y ↔ ∃ z, ¬ R z z ∧ R (e x) z ∧ R z (e y)) →
      (∀ k < N, ∀ x, P k x ↔ tail R (k+2) (e x)) →
      ∀ ρ, evalBinUn E P ρ φ ↔ evalBin R (e ∘ ρ) (transInner φ) := by
    induction φ with
    | rel u v =>
      refine ⟨0, ?_⟩
      intro A B E P R e _ he _ ρ
      have hv : ∀ a b, a ≠ thirdVar a b ∧ b ≠ thirdVar a b := by decide
      simp only [transInner, edgeFormula, evalBinUn, evalBin, Function.update_self,
        Function.update_of_ne (hv u v).1, Function.update_of_ne (hv u v).2]
      exact he _ _
    | un k u =>
      refine ⟨k+1, ?_⟩
      intro A B E P R e _ _ hp ρ
      have hv : ∀ a, a ≠ otherVar a := by decide
      rw [evalBinUn, transInner, ht R _ _ _ (hv u)]
      exact hp k (by omega) _
    | not φ ih =>
      obtain ⟨N, h⟩ := ih
      refine ⟨N, ?_⟩
      intro A B E P R e hl he hp ρ
      rw [evalBinUn, transInner, evalBin]
      exact not_congr (h E P R e hl he hp ρ)
    | and φ ψ ih ij =>
      obtain ⟨N, h⟩ := ih
      obtain ⟨M, g⟩ := ij
      refine ⟨N+M, ?_⟩
      intro A B E P R e hl he hp ρ
      rw [evalBinUn, transInner, evalBin]
      exact and_congr (h E P R e hl he (fun k hk => hp k (by omega)) ρ)
        (g E P R e hl he (fun k hk => hp k (by omega)) ρ)
    | ex v φ ih =>
      obtain ⟨N, h⟩ := ih
      refine ⟨N, ?_⟩
      intro A B E P R e hl he hp ρ
      have eq (x : A) : e ∘ Function.update ρ v x = Function.update (e ∘ ρ) v (e x) := by
        funext i
        by_cases hi : i = v <;> simp [hi]
      simp only [evalBinUn, transInner, evalBin, Function.update_self, hl,
        h E P R e hl he hp, eq]
      constructor
      · rintro ⟨x, hx⟩
        exact ⟨e x, ⟨x, rfl⟩, hx⟩
      · rintro ⟨_, ⟨x, rfl⟩, hx⟩
        exact ⟨x, hx⟩
  have enc (φ : FO3BinUn) (A : Type) (E : A → A → Prop) (P : ℕ → A → Prop)
      (ρ : Fin 3 → A) (hs : evalBinUn E P ρ φ) :
      ∃ (B : Type) (R : B → B → Prop) (σ : Fin 3 → B),
        (Finite A → Finite B) ∧ evalBin R σ (translateSat φ) := by
    obtain ⟨N, h⟩ := tr φ
    let B := A ⊕ ((A × A) ⊕ Fin (N+1))
    let R : B → B → Prop
      | .inl x, .inl y => x = y
      | .inl x, .inr (.inl p) => x = p.1 ∧ E p.1 p.2
      | .inl x, .inr (.inr i) => P (i.val - 1) x
      | .inr (.inl p), .inl y => p.2 = y
      | .inr (.inr i), .inr (.inr j) => i.val = j.val + 1
      | _, _ => False
    have hl (y : B) : R y y ↔ ∃ x : A, Sum.inl x = y := by
      rcases y with x | (p | i) <;> simp [R]
    have he (x y : A) : E x y ↔ ∃ z, ¬ R z z ∧ R (.inl x) z ∧ R z (.inl y) := by
      constructor
      · intro xy
        exact ⟨.inr (.inl (x,y)), id, ⟨rfl, xy⟩, rfl⟩
      · rintro ⟨z | (⟨a,b⟩ | i), hz, hx, hy⟩
        · exact (hz rfl).elim
        · change x = a ∧ E a b at hx
          change b = y at hy
          rw [hx.1, ← hy]
          exact hx.2
        · exact False.elim hy
    have chain (n : ℕ) (i : Fin (N+1)) :
        tail R n (.inr (.inr i)) ↔ i.val = n := by
      induction n generalizing i with
      | zero =>
        change (¬ R (.inr (.inr i)) (.inr (.inr i)) ∧ ¬ ∃ y, R (.inr (.inr i)) y) ↔ _
        constructor
        · intro hi
          by_contra hn
          exact hi.2 ⟨.inr (.inr ⟨i.val-1, by omega⟩), show i.val = i.val-1+1 by omega⟩
        · intro hi
          constructor
          · change ¬ i.val = i.val + 1
            omega
          · rintro ⟨x | (p | j), hj⟩
            · exact hj
            · exact hj
            · change i.val = j.val + 1 at hj
              omega
      | succ n ih =>
        change (∃ y, ¬ R y y ∧ R (.inr (.inr i)) y ∧ tail R n y) ↔ _
        constructor
        · rintro ⟨x | (p | j), _, hj, ht'⟩
          · exact False.elim hj
          · exact False.elim hj
          · change i.val = j.val + 1 at hj
            rw [hj, (ih j).mp ht']
        · intro hi
          let j : Fin (N+1) := ⟨n, by omega⟩
          exact ⟨.inr (.inr j), by simp [R], hi, (ih j).mpr rfl⟩
    have hp (k : ℕ) (hk : k < N) (x : A) : P k x ↔ tail R (k+2) (.inl x) := by
      change _ ↔ ∃ y, ¬ R y y ∧ R (.inl x) y ∧ tail R (k+1) y
      constructor
      · intro hx
        let j : Fin (N+1) := ⟨k+1, by omega⟩
        exact ⟨.inr (.inr j), by simp [R], hx, (chain _ j).mpr rfl⟩
      · rintro ⟨a | (p | i), hy, hx, ht'⟩
        · exact (hy rfl).elim
        · change ∃ z, ¬ R z z ∧ R (.inr (.inl p)) z ∧ tail R k z at ht'
          obtain ⟨z | (q | j), hn, hz, _⟩ := ht'
          · exact (hn rfl).elim
          · exact False.elim hz
          · exact False.elim hz
        · change P (i.val - 1) x at hx
          rw [(chain (k+1) i).mp ht', Nat.add_sub_cancel] at hx
          exact hx
    refine ⟨B, R, Sum.inl ∘ ρ, fun _hf => by unfold B; infer_instance, ?_⟩
    simp only [translateSat, evalBin]
    exact ⟨rfl, rfl, rfl, (h E P R Sum.inl hl he hp ρ).mp hs⟩
  have dec (φ : FO3BinUn) (B : Type) (R : B → B → Prop) (σ : Fin 3 → B)
      (hs : evalBin R σ (translateSat φ)) :
      ∃ (A : Type) (E : A → A → Prop) (P : ℕ → A → Prop) (ρ : Fin 3 → A),
        (Finite B → Finite A) ∧ evalBinUn E P ρ φ := by
    simp only [translateSat, evalBin] at hs
    let A := {x // R x x}
    let E (x y : A) := ∃ z, ¬ R z z ∧ R x.val z ∧ R z y.val
    let P (k : ℕ) (x : A) := tail R (k+2) x.val
    have hl (i : Fin 3) : R (σ i) (σ i) := by
      fin_cases i
      · exact hs.1
      · exact hs.2.1
      · exact hs.2.2.1
    let ρ (i : Fin 3) : A := ⟨σ i, hl i⟩
    refine ⟨A, E, P, ρ, fun _hf => by unfold A; infer_instance, ?_⟩
    obtain ⟨_, h⟩ := tr φ
    apply (h E P R Subtype.val ?_ (fun _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) ρ).mpr
    · exact hs.2.2.2
    · intro y
      constructor
      · exact fun hy => ⟨⟨y, hy⟩, rfl⟩
      · rintro ⟨x, rfl⟩
        exact x.property
  have sat (φ : FO3BinUn) : SatBinUn φ ↔ SatBin (translateSat φ) := by
    constructor
    · rintro ⟨A, _, E, P, ρ, hx⟩
      obtain ⟨B, R, σ, _, h⟩ := enc φ A E P ρ hx
      exact ⟨B, ⟨σ 0⟩, R, σ, h⟩
    · rintro ⟨B, _, R, σ, hx⟩
      obtain ⟨A, E, P, ρ, _, h⟩ := dec φ B R σ hx
      exact ⟨A, ⟨ρ 0⟩, E, P, ρ, h⟩
  refine ⟨sat, ?_, ?_, ?_⟩
  · intro φ
    constructor
    · rintro ⟨A, fa, _, E, P, ρ, hx⟩
      obtain ⟨B, R, σ, hf, h⟩ := enc φ A E P ρ hx
      have : Finite B := hf inferInstance
      exact ⟨B, Fintype.ofFinite B, ⟨σ 0⟩, R, σ, h⟩
    · rintro ⟨B, fb, _, R, σ, hx⟩
      obtain ⟨A, E, P, ρ, hf, h⟩ := dec φ B R σ hx
      have : Finite A := hf inferInstance
      exact ⟨A, Fintype.ofFinite A, ⟨ρ 0⟩, E, P, ρ, h⟩
  · intro φ
    constructor
    · intro hv B hb R σ
      rw [translateValid, evalBin]
      intro hs
      obtain ⟨A, ha, E, P, ρ, hx⟩ := (sat (.not φ)).mpr ⟨B, hb, R, σ, hs⟩
      rw [evalBinUn] at hx
      exact hx (hv A E P ρ)
    · intro hv A ha E P ρ
      by_contra hx
      obtain ⟨B, hb, R, σ, hs⟩ := (sat (.not φ)).mp
        ⟨A, ha, E, P, ρ, by rw [evalBinUn]; exact hx⟩
      have hn := hv B R σ
      rw [translateValid, evalBin] at hn
      exact hn hs
  · intro ψ
    have emb (A : Type) (R : A → A → Prop) (P : ℕ → A → Prop) (ρ : Fin 3 → A) :
        evalBin R ρ ψ ↔ evalBinUn R P ρ (embedBin ψ) := by
      induction ψ generalizing ρ with
      | rel => simp [embedBin, evalBin, evalBinUn]
      | not _ ih => simp [embedBin, evalBin, evalBinUn, ih]
      | and _ _ ih ij => simp [embedBin, evalBin, evalBinUn, ih, ij]
      | ex _ _ ih => simp [embedBin, evalBin, evalBinUn, ih]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨A, ha, R, ρ, h⟩
      exact ⟨A, ha, R, fun _ _ => False, ρ, (emb _ _ _ _).mp h⟩
    · rintro ⟨A, ha, R, P, ρ, h⟩
      exact ⟨A, ha, R, ρ, (emb _ _ P _).mpr h⟩
    · rintro ⟨A, fa, ha, R, ρ, h⟩
      exact ⟨A, fa, ha, R, fun _ _ => False, ρ, (emb _ _ _ _).mp h⟩
    · rintro ⟨A, fa, ha, R, P, ρ, h⟩
      exact ⟨A, fa, ha, R, ρ, (emb _ _ P _).mpr h⟩
    · intro h A ha R P ρ
      exact (emb A R P ρ).mp (h A R ρ)
    · intro h A ha R ρ
      exact (emb A R (fun _ _ => False) ρ).mpr (h A R _ ρ)
