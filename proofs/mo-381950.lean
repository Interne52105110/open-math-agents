import OMAStatements.S_mo_381950
import Mathlib

/-!
Induct on generated subgroups and characterize trivial commutators by commutation.
For each finite example verify closure, commutator witnesses and commutativity by enumeration.
-/

open OMA.S_mo_381950 in
theorem OMA.solution : type_of% @OMA.S_mo_381950.main := by
  have ri (G : Grp) (a : G.carrier) : G.mul a (G.inv a) = G.one := by
    calc
      _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) (G.mul a (G.inv a)) := by
        rw [G.mul_left_inv, G.one_mul]
      _ = _ := by
        rw [G.mul_assoc, ← G.mul_assoc (G.inv a), G.mul_left_inv, G.one_mul, G.mul_left_inv]
  have trivialSub (G : Grp) (S : G.carrier → Prop)
      (h : ∀ a b, S a → S b → G.mul a b = G.mul b a) :
      ∀ x, CommSub G S x → x = G.one := by
    intro x hx
    induction hx with
    | one => rfl
    | gen a b ha hb =>
      unfold OMA.S_mo_381950.comm
      rw [h a b ha hb, G.mul_assoc b a, ri, G.mul_one, ri]
    | mul _ _ ih jh => rw [ih, jh, G.one_mul]
    | inv _ ih => rw [ih]; exact (G.mul_one _).symm.trans (G.mul_left_inv _)
  have ab (G : Grp) : (∀ a b, G.mul a b = G.mul b a) ↔
      (∀ x, derivedSeries G 1 x → x = G.one) := by
    refine ⟨fun h => trivialSub G (derivedSeries G 0) (fun a b _ _ => h a b), ?_⟩
    intro h a b
    have e := h _ (CommSub.gen a b (show derivedSeries G 0 a from trivial) (show derivedSeries G 0 b from trivial))
    unfold OMA.S_mo_381950.comm at e
    have f := congrArg (fun x => G.mul (G.mul x b) a) e
    rw [G.mul_assoc _ (G.inv b), G.mul_left_inv, G.mul_one, G.mul_assoc _ (G.inv a),
      G.mul_left_inv, G.mul_one, G.one_mul] at f
    exact f
  have check (G : Grp) (P : G.carrier → Prop) (ho : P G.one)
      (hg : ∀ a b, P (comm G a b))
      (hm : ∀ a b, P a → P b → P (G.mul a b))
      (hi : ∀ a, P a → P (G.inv a))
      (hw : ∀ x, P x → ∃ a b, comm G a b = x)
      (hc : ∀ a b, P a → P b → G.mul a b = G.mul b a) :
      (∀ x, derivedSeries G 1 x ↔ P x) ∧ (∀ x, derivedSeries G 2 x → x = G.one) := by
    have sub : ∀ x, derivedSeries G 1 x → P x := by
      intro x hx
      change CommSub G (derivedSeries G 0) x at hx
      induction hx with
      | one => exact ho
      | gen a b _ _ => exact hg a b
      | mul _ _ h j => exact hm _ _ h j
      | inv _ h => exact hi _ h
    refine ⟨fun x => ⟨sub x, ?_⟩, trivialSub G (derivedSeries G 1)
      (fun a b ha hb => hc a b (sub a ha) (sub b hb))⟩
    intro hx
    obtain ⟨a,b,rfl⟩ := hw x hx
    exact CommSub.gen a b (show derivedSeries G 0 a from trivial) (show derivedSeries G 0 b from trivial)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro d r p q h h'
    have h₁ : 4 * (r : ℤ) > (d : ℤ) * d := by exact_mod_cast h
    have h₂ : (r : ℤ) ≤ d + (p : ℤ) + q := by exact_mod_cast h'
    linarith
  · intro d r h h'
    by_contra! e
    nlinarith
  · intro d r h h'
    by_contra! e
    nlinarith
  · intro G
    refine ⟨ab G, ?_⟩
    intro h n
    induction n with
    | zero => exact fun _ => trivial
    | succ n ih =>
      have he : derivedSeries G n = derivedSeries G 0 := funext fun x =>
        propext ⟨fun _ => trivial, fun _ => ih x⟩
      intro x
      rw [OMA.S_mo_381950.derivedSeries, he]
      exact h x
  · have s := check S3Grp (fun x => x.val % 2 = 0)
      (by decide)
      (by dsimp only [OMA.S_mo_381950.comm, S3Grp]; decide)
      (by dsimp only [S3Grp]; decide)
      (by dsimp only [S3Grp]; decide)
      (by dsimp only [OMA.S_mo_381950.comm, S3Grp]; decide)
      (by dsimp only [S3Grp]; decide)
    have q := check Q8Grp (fun x => x.val < 2)
      (by decide)
      (by dsimp only [OMA.S_mo_381950.comm, Q8Grp]; decide)
      (by dsimp only [Q8Grp]; decide)
      (by dsimp only [Q8Grp]; decide)
      (by dsimp only [OMA.S_mo_381950.comm, Q8Grp]; decide)
      (by dsimp only [Q8Grp]; decide)
    exact ⟨by dsimp only [S3Grp]; decide, s.1, s.2, by dsimp only [Q8Grp]; decide,
      q.1, q.2, by dsimp only [Q8Grp]; decide⟩
  · intro n hn
    have h : ∀ a b, (cyclicGrp n hn).mul a b = (cyclicGrp n hn).mul b a := by
      intro a b
      apply Fin.ext
      exact congrArg (fun t => t % n) (Nat.add_comm a.val b.val)
    exact ⟨h, (ab _).mp h⟩
