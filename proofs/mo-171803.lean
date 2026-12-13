import OMAStatements.S_mo_171803
import Mathlib

/-!
Every cone lies in the open cube, so the lattice center is unique.
The largest absolute coordinate determines the axis, and its sign determines the face.
Integrating the disk areas gives the density.
-/

open OMA.S_mo_171803 in
theorem OMA.solution : type_of% @OMA.S_mo_171803.main := by
  constructor
  · have axis {i : Fin 3} {b : Bool} {x : Point} (h : cone i b x) :
        |x i| = height i b x ∧ ∀ j, j ≠ i → |x j| < |x i| := by
      have hp := h.1
      constructor
      · cases b
        · change 0 < -x i at hp
          exact abs_of_neg (by linarith)
        · exact abs_of_pos hp
      intro j hj
      have lt : (x j)^2 < (height i b x)^2 :=
        lt_of_le_of_lt (Finset.single_le_sum (f := fun k => (x k)^2)
          (fun k _ => sq_nonneg _) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)) h.2.2
      cases b <;> simp [height] at lt <;> nlinarith [sq_abs (x i), sq_abs (x j), abs_nonneg (x i)]
    have bound {i : Fin 3} {b : Bool} {x : Point} (h : cone i b x) (j : Fin 3) :
        |x j| < 1 := by
      have hi := (axis h).1.trans_lt h.2.1
      by_cases hj : j = i
      · exact hj ▸ hi
      exact ((axis h).2 j hj).trans hi
    rintro ⟨c,i,b⟩ ⟨d,k,a⟩ hne x ⟨hc,hd⟩
    change cone i b (fun j => x j - 2 * (c j : ℝ)) at hc
    change cone k a (fun j => x j - 2 * (d j : ℝ)) at hd
    have e : c = d := by
      funext j
      obtain ⟨u,v⟩ := abs_lt.mp (bound hc j)
      obtain ⟨w,z⟩ := abs_lt.mp (bound hd j)
      have p : c j < d j + 1 := by exact_mod_cast (show (c j : ℝ) < d j + 1 by linarith)
      have q : d j < c j + 1 := by exact_mod_cast (show (d j : ℝ) < c j + 1 by linarith)
      omega
    subst d
    have eq : i = k := by
      by_contra hn
      exact lt_asymm ((axis hc).2 k (Ne.symm hn)) ((axis hd).2 i hn)
    subst k
    have p := hc.1
    have q := hd.1
    apply hne
    have hab : b = a := by
      cases b <;> cases a <;> try rfl
      · simp [height] at p q
        linarith
      · simp [height] at p q
        linarith
    rw [hab]
  · rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
