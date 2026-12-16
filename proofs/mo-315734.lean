import OMAStatements.S_mo_315734
import Mathlib

/-!
Split the list sum by the leading Boolean, then induct on the first block.
The group witness uses the identity for the second element.
-/

open OMA.S_mo_315734 in
theorem OMA.solution : type_of% @OMA.S_mo_315734.main := by
  have app (l r : List OMA.S_mo_315734.GaussianInt) : gsum (l ++ r) = gadd (gsum l) (gsum r) := by
    induction l with
    | nil => simp [gsum, gadd, gzero]
    | cons a l ih => rw [List.cons_append, gsum, ih, gsum]; simp [gadd, Int.add_assoc]
  let S (n : Nat) (f : (Fin n → Bool) → OMA.S_mo_315734.GaussianInt) := gsum ((allF2 n).map f)
  have step (n : Nat) (f : (Fin (n+1) → Bool) → OMA.S_mo_315734.GaussianInt) :
      S (n+1) f = gadd (S n fun v => f (Fin.cases false v))
        (S n fun v => f (Fin.cases true v)) := by
    simp only [S, allF2, List.map_append, List.map_map, app, Function.comp_def]
  have factor (a b n : Nat) (hn : n = a + b)
      (f : (Fin a → Bool) → OMA.S_mo_315734.GaussianInt) (g : (Fin b → Bool) → OMA.S_mo_315734.GaussianInt)
      (h : (Fin n → Bool) → OMA.S_mo_315734.GaussianInt)
      (eq : ∀ v, h v = gmul (f fun i => v ⟨i.val, by omega⟩)
        (g fun i => v ⟨a + i.val, by omega⟩)) :
      S n h = gmul (S a f) (S b g) := by
    induction a generalizing n with
    | zero =>
      have en : n = b := by omega
      subst en
      let z : Fin 0 → Bool := fun i => Fin.elim0 i
      have e : h = fun v => gmul (f z) (g v) := by
        funext v
        rw [eq]
        have u : (fun i : Fin 0 => v ⟨i.val, by omega⟩) = z := Subsingleton.elim _ _
        rw [u]
        simp
      have m (l : List (Fin n → Bool)) :
          gsum (l.map fun v => gmul (f z) (g v)) = gmul (f z) (gsum (l.map g)) := by
        induction l with
        | nil => simp [gsum, gmul, gzero]
        | cons x l ih =>
          simp only [List.map_cons, gsum, ih]
          simp only [gmul, gadd, OMA.S_mo_315734.GaussianInt.mk.injEq]
          constructor <;> ring
      have sf : S 0 f = f z := by simp [S, allF2, gsum, gadd, gzero, z]
      rw [e, sf]
      exact m _
    | succ a ih =>
      have en : n = (a+b)+1 := by omega
      subst en
      have sub (t : Bool) :
          S (a+b) (fun v => h (Fin.cases t v)) =
          gmul (S a (fun v => f (Fin.cases t v))) (S b g) := by
        apply ih (a+b) rfl
        intro v
        rw [eq]
        refine congrArg₂ gmul (congrArg f ?_) (congrArg g ?_)
        · funext i
          refine Fin.cases ?_ (fun j => ?_) i
          · rfl
          · rfl
        · funext i
          have u : (⟨a.succ + i.val, by omega⟩ : Fin (a+b+1)) =
              (⟨a + i.val, by omega⟩ : Fin (a+b)).succ := by
            apply Fin.ext
            simp [Nat.succ_add]
          rw [u]
          rfl
      rw [step, sub, sub, step a]
      simp only [gmul, gadd, OMA.S_mo_315734.GaussianInt.mk.injEq]
      constructor <;> ring
  have even : ∀ k : Fin 8, (∀ m : Fin 8, 2 ∣ m.val → abkCharTrivialOn k m) ↔
      4 ∣ k.val := by unfold abkCharTrivialOn; decide
  refine ⟨⟨?_, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩, ⟨by decide, ⟨1, 0, rfl, rfl, rfl⟩,
    even⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a b Q R
    apply factor a b _ rfl (fun x => powI (Q.q x)) (fun y => powI (R.q y))
      (fun v => powI ((quadDirectSum Q R).q v))
    intro v
    exact (by decide : ∀ i j, powI (z4Add i j) = gmul (powI i) (powI j))
      (Q.q (projLeft v)) (R.q (projRight v))
  · have u : gaussSum rp2Plus = ⟨1, 1⟩ := rfl
    rw [u]
    decide +kernel
  · refine ⟨fun _ => true, ?_, rfl⟩
    intro x
    simp [rp2Plus]
  · refine ⟨fun _ => true, ?_, rfl⟩
    intro x
    simp [kleinPlus, quadDirectSum, rp2Plus, projLeft, projRight]
  · refine ⟨fun _ => false, ?_, fun _ => rfl, rfl⟩
    intro x
    simp [torusArf1, Bool.and_comm]
  · intro G D p
    obtain ⟨a, ha⟩ := p.surjective 1
    have e := p.map_mul D.one a
    rw [D.one_mul, ha] at e
    refine ⟨a, D.one, ?_, ha, ?_⟩
    · rw [D.mul_one, D.mul_right_inv, ← D.mul_one (D.inv D.one), D.mul_left_inv]
    · exact (by decide : ∀ i : Fin 2, 1 = z2Group.mul i 1 → i = 0) _ e
  · intro H h d k
    exact ⟨fun u => (by decide : ∀ i : Fin 8, 8 ∣ i.val * 2 → 4 ∣ i.val) k (u _ h),
      fun u m hm => (even k).mpr u m (d m hm)⟩
  · unfold abkCharTrivialOn
    decide
  · unfold abkCharTrivialOn
    decide
  · unfold abkCharTrivialOn
    decide
