import OMAStatements.S_mo_260008
import Mathlib

/-!
Encode the free initial bits by a finite function. With a nonempty tail
the last bit is determined by the XOR of its predecessors.
-/

open OMA.S_mo_260008 in
theorem OMA.solution : type_of% @OMA.S_mo_260008.main := by
  classical
  have card : ∀ (P : (ℕ → Bool) → Prop) (d : ℕ)
      (build : (Fin d → Bool) → ℕ → Bool),
      (∀ a, P (build a)) → (∀ a (i : Fin d), build a i.val = a i) →
      (∀ f, P f → build (fun i => f i.val) = f) → HasCard P (2^d) := by
    intro P d build good readback recover
    let e := Fintype.equivFinOfCardEq (α := Fin d → Bool) (n := 2^d) (by simp)
    let dec := fun m => if h : m < 2^d then build (e.symm ⟨m,h⟩) else fun _ => false
    refine ⟨fun f => (e fun i => f i.val).val, dec, ?_, ?_⟩
    · intro f hf
      refine ⟨Fin.isLt _, ?_⟩
      simp [dec, recover f hf]
    · intro m hm
      dsimp [dec]
      rw [dif_pos hm]
      refine ⟨good _, ?_⟩
      simp [readback]
  intro n
  let pad := fun {d : ℕ} (a : Fin d → Bool) (i : ℕ) =>
    if h : i < d then a ⟨i,h⟩ else false
  have res : ∀ f, IsH1Class n 0 f → restrictClass n f = f := by
    intro f h
    funext i
    unfold restrictClass
    split
    · rfl
    · exact (h.1 i (by omega)).symm
  have parity : ∀ k f, IsH1Class n (k+1) f ↔
      (∀ i, n+k+1 ≤ i → f i = false) ∧ f (n+k) = coboundary1 n k f := by
    intro k f
    unfold IsH1Class
    rw [← Nat.add_assoc]
    apply and_congr_right
    intro _
    change (xor (coboundary1 n k f) (f (n+k)) = false ↔ f (n+k) = coboundary1 n k f)
    cases coboundary1 n k f <;> cases f (n+k) <;> decide
  have same : ∀ k (f g : ℕ → Bool), (∀ i, i < n+k → f i = g i) →
      coboundary1 n k f = coboundary1 n k g := by
    intro k f g h
    unfold coboundary1
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [xorList, xorList, ih (fun i hi => h i (by omega)), h _ (by omega)]
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩⟩
  · simp [IsB2Zero, coboundary1, xorList]
  · rw [show (2-eulerChar n 0).toNat = n by unfold eulerChar; omega]
    apply card _ n pad
    · intro a
      exact ⟨fun i hi => dif_neg (by omega), rfl⟩
    · intro a i
      exact dif_pos i.isLt
    · intro f hf
      funext i
      dsimp [pad]
      split
      · rfl
      · exact (hf.1 i (by omega)).symm
  · rintro (_|k) hk
    · omega
    rw [show (1-eulerChar n (k+1)).toNat = n+k by unfold eulerChar; omega,
        show (2-eulerChar n (k+1)).toNat = n+k+1 by unfold eulerChar; omega,
        show (1-eulerChar n (k+1+1)).toNat = n+k+1 by unfold eulerChar; omega,
        pow_succ]
    have zero : ∀ j (f : ℕ → Bool), (∀ i, n ≤ i → f i = false) →
        coboundary1 n j f = false := by
      intro j f hf
      unfold coboundary1
      induction j with
      | zero => rfl
      | succ j ih => rw [xorList, ih, hf _ (by omega)]; rfl
    refine ⟨?_, ?_, mul_comm _ _, ?_, ?_, ?_, mul_comm _ _⟩
    · let f := fun i : ℕ => decide (i = n+k)
      refine ⟨f, fun i hi => by simp [f, show i ≠ n+k by omega], ?_⟩
      have t := same k f (fun _ => false) (fun i hi => by simp [f, hi.ne])
      rw [zero k _ (fun _ _ => rfl)] at t
      change xor (coboundary1 n k f) (f (n+k)) = true
      rw [t]
      simp [f]
    · let build := fun (a : Fin (n+k) → Bool) (i : ℕ) =>
        if i = n+k then coboundary1 n k (pad a) else pad a i
      apply card _ (n+k) build
      · intro a
        rw [parity]
        constructor
        · intro i hi
          simp [build, pad, show i ≠ n+k by omega, show ¬ i < n+k by omega]
        · rw [same k (build a) (pad a) (fun i hi => if_neg hi.ne)]
          exact if_pos rfl
      · intro a i
        simp [build, i.isLt.ne, pad]
      · intro f hf
        rw [parity] at hf
        let a : Fin (n+k) → Bool := fun i => f i.val
        have ha : ∀ i, i < n+k → pad a i = f i := fun i hi => dif_pos hi
        funext i
        change build a i = f i
        unfold build
        split
        · subst i
          exact (same k _ _ ha).trans hf.2.symm
        · by_cases hi : i < n+k
          · exact ha i hi
          · rw [hf.1 i (by omega)]
            exact dif_neg hi
    · have h : 0 < 2^(n+k) := by positivity
      omega
    · intro f hf
      rw [res f hf]
      exact ⟨fun i hi => hf.1 i (by omega), zero _ _ hf.1⟩
    · intro f g hf hg h
      rwa [res f hf, res g hg] at h
  · intro f hf
    rw [parity 0] at hf
    have h : IsH1Class n 0 f := by
      refine ⟨?_, rfl⟩
      intro i hi
      by_cases e : i = n
      · subst i
        exact hf.2
      · exact hf.1 i (by omega)
    exact ⟨f, h, res f h⟩
  · congr 1
    unfold eulerChar
    omega
