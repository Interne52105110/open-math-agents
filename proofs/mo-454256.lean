import OMAStatements.S_mo_454256
import Mathlib

/-!
The signed count of points is invariant under permutation and vanishes on the ends of any
list of pieces. So a bordism from `k` positive points to `q` forces the signed sum of `q` to be
`k`, and the signed sum is at most the length. A list of length at least two cannot inject into
`Unit`.
-/

open OMA.S_mo_454256 in
theorem OMA.solution : type_of% @OMA.S_mo_454256.main := by
  have hs : ∀ l : List Bool,
      signedSum l = (l.map (fun b : Bool => if b then (1 : Int) else -1)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons b bs ih => rw [signedSum, ih, List.map_cons, List.sum_cons]
  have happ : ∀ l1 l2 : List Bool, signedSum (l1 ++ l2) = signedSum l1 + signedSum l2 := by
    intro l1 l2
    rw [hs, hs, hs, List.map_append, List.sum_append]
  have hends : ∀ w : List Piece, signedSum (ends w) = 0 := by
    intro w
    induction w with
    | nil => rfl
    | cons p ps ih =>
      cases p with
      | circle => exact ih
      | interval b =>
        show (if b then (1 : Int) else -1) + ((if (!b) then 1 else -1) + signedSum (ends ps)) = 0
        rw [ih]
        cases b <;> decide
  have hbound : ∀ l : List Bool, signedSum l ≤ l.length := by
    intro l
    induction l with
    | nil => simp [signedSum]
    | cons b bs ih =>
      show (if b then (1 : Int) else -1) + signedSum bs ≤ ((bs.length + 1 : Nat) : Int)
      split <;> omega
  have hr : ∀ k : Nat, signedSum ((List.replicate k true).map Bool.not) = -(k : Int) := by
    intro k
    induction k with
    | zero => simp [signedSum]
    | succ n ih =>
      show (-1 : Int) + signedSum ((List.replicate n true).map Bool.not) = -((n + 1 : Nat) : Int)
      rw [ih]
      omega
  intro k
  have key : ∀ q : List Bool, OrientedBordism (List.replicate k true) q → k ≤ q.length := by
    rintro q ⟨w, hp⟩
    have h1 : signedSum ((List.replicate k true).map Bool.not ++ q) = signedSum (ends w) := by
      rw [hs, hs]
      exact (hp.map _).sum_eq
    rw [happ, hr, hends] at h1
    have h2 := hbound q
    omega
  refine ⟨fun i j h => Fin.ext (congrArg Prod.fst h), key, ?_⟩
  rintro hk q hb ⟨f, hf⟩
  have hl := key q hb
  have h3 := hf ⟨0, by omega⟩ ⟨1, by omega⟩ (Subsingleton.elim _ _)
  exact absurd (congrArg Fin.val h3) (by simp)
