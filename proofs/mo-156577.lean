import OMAStatements.S_mo_156577
import Mathlib

/-!
Use the Boolean field for existence. The first coordinate of the second jet
vanishes on D. On E inversion swaps two distinct points above one.
-/

open OMA.S_mo_156577  in
theorem OMA.solution : type_of% @OMA.S_mo_156577.main := by
  constructor
  · exact ⟨{ K := Bool
             zero := false
             one := true
             add := xor
             mul := and
             add_assoc := by decide
             add_comm := by decide
             zero_add := by decide
             add_self := by decide
             mul_assoc := by decide
             mul_comm := by decide
             one_mul := by decide
             zero_mul := by decide
             left_distrib := by decide
             one_ne_zero := by decide
             inv_exists := by decide
             mul_eq_zero := by decide }⟩
  intro k
  have az (x) : k.add x k.zero = x := by rw [k.add_comm, k.zero_add]
  have mz (x) : k.mul x k.zero = k.zero := by rw [k.mul_comm, k.zero_mul]
  have sq (x) (h : k.mul x x = k.zero) : x = k.zero :=
    (k.mul_eq_zero _ _ h).elim id id
  have sm : SmoothCubics k := by
    refine ⟨?_, fun x y z hx hz hy => ⟨sq x hx, sq y hy, sq z hz⟩⟩
    intro x y z h e g
    have hx : x = k.zero := by
      rcases k.mul_eq_zero _ _ e with hx | hz
      · exact hx
      · rw [hz, mz, k.zero_add] at h
        exact sq x h
    rw [hx, k.zero_mul, az] at h
    rw [hx, k.zero_mul, k.zero_add] at g
    rcases k.mul_eq_zero _ _ h with hy | hz
    · rw [hy, k.zero_mul, k.zero_add] at g
      exact ⟨hx, hy, sq z g⟩
    · rw [hz, k.zero_mul, az] at g
      exact ⟨hx, sq y g, hz⟩
  have d (p q) (h : invD k p q) : p = q := by
    obtain ⟨hp, _, h₁, h₂⟩ := h
    have e := congrArg Prod.fst hp
    change k.add p.2.1 k.zero = k.zero at e
    rw [az] at e
    apply Prod.ext
    · simpa [plus, times, e, k.zero_mul, az] using h₁.symm
    · simpa [plus, times, e, k.zero_mul, az] using h₂.symm
  let p : Point k := ((k.one, k.one), k.zero, k.zero)
  let q : Point k := ((k.one, k.zero), k.zero, k.zero)
  have he : invE k p q := by
    simp [invE, onE, invertWith, p, q, plus, times, k.zero_mul, k.one_mul, az, k.zero_add]
  have ne : p ≠ q := fun h => k.one_ne_zero (congrArg (fun z : Point k => z.1.2) h)
  refine ⟨sm, d, ⟨p, q, he, ne⟩, ?_, ?_⟩
  · rintro ⟨f, inj, hf⟩
    apply ne
    apply inj p q he.1 he.2.1
    have cancel (a b) (h : k.add a b = k.zero) : a = b := by
      rw [← az a, ← h, ← k.add_assoc, k.add_self, k.zero_add]
    exact Prod.ext (cancel _ _ (congrArg Prod.fst (hf p q he)))
      (cancel _ _ (congrArg Prod.snd (hf p q he)))
  · rintro ⟨f, inj, hf⟩
    exact ne (inj p q he.1 he.2.1 (d _ _ (hf p q he)))
