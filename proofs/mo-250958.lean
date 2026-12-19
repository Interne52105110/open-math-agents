import OMAStatements.S_mo_250958
import Mathlib

/-!
The bits `bit z b` are central and multiply by xor. Moving a generator `e j` leftwards past
the descending word on the indices below `j` produces the sign `z` to the power of the number of
letters used. Induction on the length then gives the product formula with the Whitney sum, and
the two factors `bit z c` cancel.
-/

open OMA.S_mo_250958 in
theorem OMA.solution : type_of% @OMA.S_mo_250958.main := by
  intro G _ z e n hz hc he ha x y a b c
  have hC : ∀ (b : Bool) (g : G), Commute (bit z b) g := by
    intro b g
    cases b
    · simp [bit]
    · exact hc g
  have hbit : ∀ b c : Bool, bit z (xor b c) = bit z b * bit z c := by
    intro b c
    cases b <;> cases c <;> simp [bit, hz]
  have key : ∀ m j, m ≤ j → j < n →
      word e x m * e j = bit z (total x m) * (e j * word e x m) := by
    intro m
    induction m with
    | zero => intro j _ _; simp [word, total, bit]
    | succ m ih =>
      intro j hj hjn
      have hu : bit (e m) (x m) * e j = bit z (x m) * (e j * bit (e m) (x m)) := by
        cases hxm : x m
        · simp [bit]
        · exact ha m j (by omega) hjn
      calc word e x (m+1) * e j
          = bit (e m) (x m) * (word e x m * e j) := by simp only [word, mul_assoc]
        _ = bit (e m) (x m) * (bit z (total x m) * (e j * word e x m)) := by
            rw [ih j (by omega) hjn]
        _ = bit z (total x m) * ((bit (e m) (x m) * e j) * word e x m) := by
            rw [(hC (total x m) (bit (e m) (x m))).symm.left_comm, mul_assoc]
        _ = bit z (total x m) * ((bit z (x m) * (e j * bit (e m) (x m))) * word e x m) := by
            rw [hu]
        _ = bit z (total x (m+1)) * (e j * word e x (m+1)) := by
            simp only [total, word, hbit, mul_assoc]
            exact (hC (total x m) (bit z (x m))).left_comm _
  have hmain : ∀ m, m ≤ n → word e x m * word e y m =
      bit z (whitney x y m) * word e (fun i => xor (x i) (y i)) m := by
    intro m
    induction m with
    | zero => intro _; simp [word, whitney, bit]
    | succ m ih =>
      intro hm
      have hv : word e x m * bit (e m) (y m) =
          bit z (total x m && y m) * (bit (e m) (y m) * word e x m) := by
        cases hym : y m
        · simp [bit]
        · rw [Bool.and_true]
          exact key m m le_rfl (by omega)
      have hsq : bit (e m) (x m) * bit (e m) (y m) = bit (e m) (xor (x m) (y m)) := by
        cases x m <;> cases y m <;> simp [bit, he m (by omega)]
      calc word e x (m+1) * word e y (m+1)
          = bit (e m) (x m) * ((word e x m * bit (e m) (y m)) * word e y m) := by
            simp only [word, mul_assoc]
        _ = bit (e m) (x m) * ((bit z (total x m && y m) * (bit (e m) (y m) * word e x m)) *
              word e y m) := by rw [hv]
        _ = bit z (total x m && y m) * ((bit (e m) (x m) * bit (e m) (y m)) *
              (word e x m * word e y m)) := by
            simp only [mul_assoc]
            exact (hC _ _).symm.left_comm _
        _ = bit z (whitney x y (m+1)) * word e (fun i => xor (x i) (y i)) (m+1) := by
            rw [hsq, ih (by omega)]
            simp only [whitney, word, hbit, mul_assoc]
            rw [(hC (whitney x y m) _).symm.left_comm]
  have hcc : ∀ g : G, bit z c * (bit z c * g) = g := by
    intro g
    rw [← mul_assoc, ← hbit]
    cases c <;> simp [bit]
  calc bit z a * word e x n * (bit z b * word e y n)
      = bit z a * (bit z b * (word e x n * word e y n)) := by
        simp only [mul_assoc]
        rw [(hC b (word e x n)).symm.left_comm]
    _ = bit z a * (bit z b * (bit z (whitney x y n) * word e (fun i => xor (x i) (y i)) n)) := by
        rw [hmain n le_rfl]
    _ = _ := by
        simp only [hbit, mul_assoc]
        rw [hcc, (hC (whitney x y n) (bit z a)).left_comm, (hC (whitney x y n) (bit z b)).left_comm]
