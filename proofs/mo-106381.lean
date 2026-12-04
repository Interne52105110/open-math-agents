import OMAStatements.S_mo_106381
import Mathlib

/-!
Write `x ≤ y` for the Bousfield order (`y * z = 0` implies `x * z = 0`).

Forward direction. The hypothesis says that `f n * z = 0` for all `n` only when `z = 0`, so every
nonzero `x` has an index `n` with `f n * x ≠ 0`. The product `y = f n * x` lies below both `f n`
and `x`, and minimality of `f n` gives `f n ≤ y ≤ x`. This yields an atom below every nonzero
class, and for an atom `a` in place of `x` minimality of `a` also gives `a ≤ y`, hence
`a ≤ f n ≤ a`. Finally `a * a = 0` would give `y * a = 0`, hence `f n * a = 0` by `f n ≤ y`.

Backward direction. If `f n * z = 0` for all `n` and `z ≠ 0`, take an atom `a ≤ z` and an index
`n` with `a ≤ f n`: then `a * z = 0`, hence `a * a = 0`, which is excluded.
-/

theorem OMA.solution : type_of% @OMA.S_mo_106381.main := by
  intro M _ _ wedge hw
  constructor
  · rintro ⟨f, hf, hz⟩
    have key : ∀ x : M, x ≠ 0 → ∃ n, f n * x ≠ 0 := by
      intro x hx
      by_contra hcon
      exact hx ((one_mul x).symm.trans ((hz x).mp ((hw f x).mpr
        fun n => Classical.byContradiction fun h => hcon ⟨n, h⟩)))
    have low : ∀ (n : ℕ) (x : M), OMA.S_mo_106381.BLe (f n * x) (f n) := by
      intro n x z hz'
      rw [mul_right_comm, hz', zero_mul]
    have low' : ∀ (n : ℕ) (x : M), OMA.S_mo_106381.BLe (f n * x) x := by
      intro n x z hz'
      rw [mul_assoc, hz', mul_zero]
    refine ⟨⟨f, hf, ?_⟩, ?_, ?_⟩
    · intro a ha
      obtain ⟨n, hn⟩ := key a ha.1
      have h2 : OMA.S_mo_106381.BLe (f n) (f n * a) := (hf n).2 (f n * a) hn (low n a)
      have h4 : OMA.S_mo_106381.BLe a (f n * a) := ha.2 (f n * a) hn (low' n a)
      exact ⟨n, fun z hz' => h4 z (low n a z hz'), fun z hz' => h2 z (low' n a z hz')⟩
    · intro x hx
      obtain ⟨n, hn⟩ := key x hx
      have h2 : OMA.S_mo_106381.BLe (f n) (f n * x) := (hf n).2 (f n * x) hn (low n x)
      exact ⟨f n, hf n, fun z hz' => h2 z (low' n x z hz')⟩
    · intro a ha haa
      obtain ⟨n, hn⟩ := key a ha.1
      have h2 : OMA.S_mo_106381.BLe (f n) (f n * a) := (hf n).2 (f n * a) hn (low n a)
      have h3 : f n * a * a = 0 := by rw [mul_assoc, haa, mul_zero]
      exact hn (h2 a h3)
  · rintro ⟨⟨f, hf, hcov⟩, hbelow, hsq⟩
    refine ⟨f, hf, fun z => ?_⟩
    rw [hw f z, one_mul]
    constructor
    · intro hall
      by_contra hz0
      obtain ⟨a, ha, hle⟩ := hbelow z hz0
      obtain ⟨n, hn1, _⟩ := hcov a ha
      have h1 : a * z = 0 := hn1 z (hall n)
      have h2 : z * a = 0 := by rw [mul_comm, h1]
      exact hsq a ha (hle a h2)
    · intro hz0 n
      rw [hz0, mul_zero]
