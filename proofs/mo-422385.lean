import OMAStatements.S_mo_422385
import Mathlib

/-!
Compare compatible sequences at one level and propagate both ways.
Jacobi kills the third bracket. The constant sequence escapes polynomial truncations.
-/

open OMA.S_mo_422385 in
theorem OMA.solution : type_of% @OMA.S_mo_422385.main := by
  have inj (W : CompletionTower) :
      (∀ x y, toInvLim W x = toInvLim W y → x = y) ↔
      (∀ x y, (∀ n, W.κ n x = W.κ n y) → x = y) :=
    ⟨fun h x y e => h x y (Subtype.ext (funext e)),
     fun h x y e => h x y fun n => congrArg (fun s : InvLim W => s.val n) e⟩
  have br (A : ShiftedLieAlg) (x : A.L) (n : ℕ) (hn : 2 ≤ n) :
      iterBr A x n = A.zero := by
    induction n, hn using Nat.le_induction with
    | base => exact A.no_3_torsion _ (A.jacobi x x x)
    | succ n _ ih => rw [iterBr, ih, A.br_zero_right]
  refine ⟨⟨inj, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨br, rfl, ?_, br _ _⟩, ?_, ?_⟩
  · intro W
    rw [inj]
    apply and_congr_right
    intro _
    constructor
    · intro h s
      obtain ⟨x, rfl⟩ := h s
      exact ⟨x, fun _ => rfl⟩
    · intro h s
      obtain ⟨x, hx⟩ := h s
      exact ⟨x, Subtype.ext (funext hx)⟩
  · intro W N hi hs hp
    refine ⟨(inj W).mpr fun x y h => hi x y (h N), ?_⟩
    intro s
    obtain ⟨x, hx⟩ := hs (s.val N)
    refine ⟨x, Subtype.ext (funext ?_)⟩
    intro n
    change W.κ n x = s.val n
    rcases le_total N n with h | h
    · induction n, h using Nat.le_induction with
      | base => exact hx
      | succ k hk ih => apply hp k hk; rw [W.compat, s.property, ih]
    · exact Nat.decreasingInduction (motive := fun k _ => W.κ k x = s.val k)
        (fun k _ ih => by rw [← W.compat k x, ih, s.property]) hx h
  · intro c hc B
    refine ⟨(B+1).toNat, fun n hn => ?_⟩
    change B ≤ (n : ℤ) * (c + 1) - 1
    have h : B + 1 ≤ (n : ℤ) := by omega
    nlinarith
  · intro c
    constructor
    · intro h
      obtain ⟨N, hN⟩ := h 1
      have hh : 1 ≤ (N : ℤ) * c := hN N le_rfl
      by_contra! hle
      have : c ≤ 0 := by omega
      nlinarith
    · intro hc B
      refine ⟨B.toNat, fun n hn => ?_⟩
      change B ≤ (n : ℤ) * c
      have h : B ≤ (n : ℤ) := by omega
      nlinarith
  · exact fun h => one_ne_zero (congrArg Prod.snd h : (1 : ℤ) = 0)
  · apply (inj _).mpr
    intro x y h
    apply Subtype.ext
    funext k
    exact congrFun (h (k+1)) ⟨k, Nat.lt_succ_self k⟩
  · intro h
    obtain ⟨x, hx⟩ := h ⟨fun _ _ => (1 : ℤ), fun _ => rfl⟩
    obtain ⟨N, hN⟩ := x.property
    have he : x.val N = 1 :=
      congrArg (fun s : InvLim polyTruncTower => s.val (N+1) ⟨N, Nat.lt_succ_self N⟩) hx
    exact zero_ne_one ((hN N le_rfl).symm.trans he)
