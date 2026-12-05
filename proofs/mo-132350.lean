import OMAStatements.S_mo_132350
import Mathlib

/-!
First part. To each square `s i` attach two booleans: whether its centre is to the right of the
centre of `a`, and whether it is above. If two squares had the same pair, their centres would lie
on the same side of `a` in both directions, and since each of them is at least as large as `a` and
overlaps `a`, they would overlap each other. So the map into the four pairs is injective and
`n ≤ 4`.

Second part. Around the square of half side `1` at the origin, the five squares of half side `1`
centred at `(2, 2)`, `(2, 0)`, `(2, -2)`, `(0, 2)`, `(0, -2)` all touch it and no two of them
overlap, so the bound fails for touching.
-/

theorem OMA.solution : type_of% @OMA.S_mo_132350.main := by
  constructor
  · intro n a s h1 h2
    have hinj : Function.Injective
        (fun i : Fin n => (decide (a.x ≤ (s i).x), decide (a.y ≤ (s i).y))) := by
      intro i j hij
      by_contra hne
      apply h2 i j hne
      simp only [Prod.mk.injEq, decide_eq_decide] at hij
      obtain ⟨hx, hy⟩ := hij
      have hi := h1 i
      have hj := h1 j
      simp only [OMA.S_mo_132350.hit, abs_lt] at hi hj
      obtain ⟨hri, ⟨hxi1, hxi2⟩, hyi1, hyi2⟩ := hi
      obtain ⟨hrj, ⟨hxj1, hxj2⟩, hyj1, hyj2⟩ := hj
      show |(s i).x - (s j).x| < (s i).r + (s j).r ∧ |(s i).y - (s j).y| < (s i).r + (s j).r
      rw [abs_lt, abs_lt]
      refine ⟨?_, ?_⟩
      · by_cases c : a.x ≤ (s i).x
        · have c' := hx.mp c
          constructor <;> linarith
        · have c' : (s j).x < a.x := not_le.mp fun h => c (hx.mpr h)
          have c'' := not_le.mp c
          constructor <;> linarith
      · by_cases c : a.y ≤ (s i).y
        · have c' := hy.mp c
          constructor <;> linarith
        · have c' : (s j).y < a.y := not_le.mp fun h => c (hy.mpr h)
          have c'' := not_le.mp c
          constructor <;> linarith
    have hcard := Fintype.card_le_of_injective _ hinj
    simpa using hcard
  · intro h
    refine absurd (h 5 ⟨0, 0, 1, one_pos⟩
      (fun i => ⟨![2, 2, 2, 0, 0] i, ![2, 0, -2, 2, -2] i, 1, one_pos⟩) ?_ ?_) (by norm_num)
    · intro i
      refine ⟨le_refl _, ?_⟩
      show |(0 : ℝ) - ![2, 2, 2, 0, 0] i| ≤ 1 + 1 ∧ |(0 : ℝ) - ![2, 0, -2, 2, -2] i| ≤ 1 + 1
      fin_cases i <;> norm_num
    · intro i j hij
      show ¬ (|(![2, 2, 2, 0, 0] i : ℝ) - ![2, 2, 2, 0, 0] j| < 1 + 1 ∧
        |(![2, 0, -2, 2, -2] i : ℝ) - ![2, 0, -2, 2, -2] j| < 1 + 1)
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | norm_num
