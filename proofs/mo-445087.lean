import OMAStatements.S_mo_445087
import Mathlib

/-!
In the abstract `𝔽₂`-vector space we first compute the lift of a cons:
`johnsonLift (x :: L) = x + (johnsonLift L + z)`, using that the parity flips.
Every claim then follows by associativity/commutativity and `z + z = 0`:
moves change the lift by `z + z`, chains by induction, concatenation by induction,
and the spin-structure claims by additivity of `ξ`. The turning-number checks
are finite computations.
-/

open OMA.S_mo_445087 in
theorem OMA.solution : type_of% @OMA.S_mo_445087.main := by
  refine ⟨?_, by decide⟩
  intro H addH zeroH z hassoc hcomm hzero hself
  have iA : Std.Associative addH := ⟨hassoc⟩
  have iC : Std.Commutative addH := ⟨hcomm⟩
  have hz0 : ∀ x, addH zeroH x = x := fun x => by rw [hcomm, hzero]
  have hfold : ∀ (L : List H) (a : H), L.foldl addH a = addH a (L.foldl addH zeroH) := by
    intro L
    induction L with
    | nil => intro a; rw [List.foldl_nil, List.foldl_nil, hzero]
    | cons x xs ih =>
      intro a
      rw [List.foldl_cons, List.foldl_cons, ih (addH a x), ih (addH zeroH x), hz0, hassoc]
  have hpar : ∀ n, parityBool (n + 1) = !parityBool n := by
    intro n
    unfold parityBool
    have h01 := Nat.mod_two_eq_zero_or_one n
    have h2 : (n + 1) % 2 = 1 - n % 2 := by omega
    rw [h2]
    rcases h01 with h | h <;> simp [h]
  have hE : ∀ b : Bool, (if (!b) = true then z else zeroH) =
      addH (if b = true then z else zeroH) z := by
    intro b
    cases b <;> simp [hself, hz0]
  have hS : ∀ x (L : List H), (x :: L).foldl addH zeroH = addH x (L.foldl addH zeroH) := by
    intro x L
    rw [List.foldl_cons, hfold, hz0]
  have hJcons : ∀ x (L : List H), johnsonLift addH zeroH z (x :: L) =
      addH x (addH (johnsonLift addH zeroH z L) z) := by
    intro x L
    unfold johnsonLift
    rw [hS, List.length_cons, hpar, hE, hassoc, hassoc]
  have hJnil : johnsonLift addH zeroH z [] = zeroH := by
    unfold johnsonLift
    rw [List.foldl_nil, List.length_nil, show parityBool 0 = false from rfl,
      if_neg Bool.false_ne_true, hzero]
  have hband : ∀ u v t (rest : List H), addH t (addH u v) = z →
      johnsonLift addH zeroH z (u :: v :: rest) = johnsonLift addH zeroH z (t :: rest) := by
    intro u v t rest huvt
    have ht : t = addH z (addH u v) := by
      rw [← huvt, hassoc, hself, hzero]
    subst ht
    rw [hJcons, hJcons, hJcons]
    ac_rfl
  have hbirth : ∀ rest : List H,
      johnsonLift addH zeroH z rest = johnsonLift addH zeroH z (z :: rest) := by
    intro rest
    rw [hJcons, hcomm (johnsonLift addH zeroH z rest) z, ← hassoc, hself, hz0]
  have hmove : ∀ L₁ L₂ : List H, johnsonMove addH zeroH z L₁ L₂ →
      johnsonLift addH zeroH z L₁ = johnsonLift addH zeroH z L₂ := by
    rintro L₁ L₂ (⟨hlen, hsum⟩ | ⟨rest, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨u, v, t, rest, huvt, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · unfold johnsonLift
      rw [hlen, hsum]
    · exact hbirth _
    · exact (hbirth _).symm
    · exact hband u v t rest huvt
    · exact (hband u v t rest huvt).symm
  have happ : ∀ L₁ L₂ : List H, johnsonLift addH zeroH z (L₁ ++ L₂) =
      addH (johnsonLift addH zeroH z L₁) (johnsonLift addH zeroH z L₂) := by
    intro L₁ L₂
    induction L₁ with
    | nil => rw [List.nil_append, hJnil, hz0]
    | cons x xs ih =>
      rw [List.cons_append, hJcons, hJcons, ih]
      ac_rfl
  refine ⟨?_, hmove, ?_, happ, ?_, ?_⟩
  · intro u v t ht
    rw [hJcons, hJcons, hJcons, hJnil, ht, hz0, hassoc v z z, hself, hzero,
      hassoc (addH u v) z z, hself, hzero]
  · intro chain
    induction chain with
    | nil =>
      intro L₁ L₂ h
      simp at h
    | cons A rest ih =>
      intro L₁ L₂ h1 h2 hc
      cases rest with
      | nil =>
        obtain rfl : A = L₁ := by simpa using h1
        obtain rfl : A = L₂ := by simpa using h2
        rfl
      | cons B rest' =>
        obtain ⟨hm, hc'⟩ := hc
        obtain rfl : A = L₁ := by simpa using h1
        rw [hmove A B hm]
        exact ih B L₂ rfl (by simpa using h2) hc'
  · intro ξ hξ hξ0 hξz
    refine ⟨?_, ?_⟩
    · intro L₁ L₂
      unfold spinQuad
      rw [happ, hξ]
    · intro L₁ L₂ L₃ k h
      unfold spinQuad
      rw [h, hξ, hξ]
      congr 1
      cases parityBool k <;> simp [hξz, hξ0]
  · intro ξ₁ ξ₂ _ _ h1 h2
    refine ⟨?_, fun _ => rfl⟩
    simp [h1, h2, addMod2]
