import OMAStatements.S_mo_414995
import Mathlib

/-!
(a) m + n i = (2m)/2 + n i. (b) An endomorphism of L sends 1 into L, so it lies in L; conversely
L is closed under products. (c) An endomorphism of L' sends 1/2 to a/2 + b i, so it equals
a + 2b i; conversely (m + 2n i)(a/2 + b i) = (ma - 4nb)/2 + (mb + na) i. (d) i lies in End L but
not in End L', since its imaginary part 1 is not even.
-/

theorem OMA.solution : type_of% @OMA.S_mo_414995.main := by
  have ha : OMA.S_mo_414995.L ⊆ OMA.S_mo_414995.L' := by
    intro z hz
    obtain ⟨m, n, rfl⟩ := hz
    exact show ∃ c d : ℤ, _ = (c : ℂ) / 2 + (d : ℂ) * Complex.I from
      ⟨2 * m, n, by push_cast; ring⟩
  have hb : ∀ α : ℂ, α ∈ OMA.S_mo_414995.EndSet OMA.S_mo_414995.L ↔
      ∃ m n : ℤ, α = (m : ℂ) + (n : ℂ) * Complex.I := by
    intro α
    constructor
    · intro hα
      have hα' : ∀ z, z ∈ OMA.S_mo_414995.L → α * z ∈ OMA.S_mo_414995.L := hα
      have h1 : (1 : ℂ) ∈ OMA.S_mo_414995.L :=
        show ∃ c d : ℤ, (1 : ℂ) = (c : ℂ) + (d : ℂ) * Complex.I from ⟨1, 0, by simp⟩
      obtain ⟨m, n, hmn⟩ := hα' 1 h1
      rw [mul_one] at hmn
      exact ⟨m, n, hmn⟩
    · rintro ⟨m, n, rfl⟩
      show ∀ z, z ∈ OMA.S_mo_414995.L → _ ∈ OMA.S_mo_414995.L
      intro z hz
      obtain ⟨a, b, rfl⟩ := hz
      exact show ∃ c d : ℤ, _ = (c : ℂ) + (d : ℂ) * Complex.I from
        ⟨m * a - n * b, m * b + n * a, by
          push_cast
          linear_combination ((n : ℂ) * b) * Complex.I_sq⟩
  have hc : ∀ α : ℂ, α ∈ OMA.S_mo_414995.EndSet OMA.S_mo_414995.L' ↔
      ∃ m n : ℤ, α = (m : ℂ) + ((2 : ℂ) * (n : ℂ)) * Complex.I := by
    intro α
    constructor
    · intro hα
      have hα' : ∀ z, z ∈ OMA.S_mo_414995.L' → α * z ∈ OMA.S_mo_414995.L' := hα
      have h1 : (1 / 2 : ℂ) ∈ OMA.S_mo_414995.L' :=
        show ∃ c d : ℤ, (1 / 2 : ℂ) = (c : ℂ) / 2 + (d : ℂ) * Complex.I from ⟨1, 0, by simp⟩
      obtain ⟨a, b, hab⟩ := hα' (1 / 2) h1
      exact ⟨a, b, by linear_combination 2 * hab⟩
    · rintro ⟨m, n, rfl⟩
      show ∀ z, z ∈ OMA.S_mo_414995.L' → _ ∈ OMA.S_mo_414995.L'
      intro z hz
      obtain ⟨a, b, rfl⟩ := hz
      exact show ∃ c d : ℤ, _ = (c : ℂ) / 2 + (d : ℂ) * Complex.I from
        ⟨m * a - 4 * n * b, m * b + n * a, by
          push_cast
          linear_combination (2 * (n : ℂ) * b) * Complex.I_sq⟩
  have hd : OMA.S_mo_414995.EndSet OMA.S_mo_414995.L ≠
      OMA.S_mo_414995.EndSet OMA.S_mo_414995.L' := by
    intro heq
    have hI : Complex.I ∈ OMA.S_mo_414995.EndSet OMA.S_mo_414995.L :=
      (hb Complex.I).mpr ⟨0, 1, by simp⟩
    rw [heq] at hI
    obtain ⟨m, n, h⟩ := (hc Complex.I).mp hI
    have him := congrArg Complex.im h
    simp at him
    have h5 : ((2 * n : ℤ) : ℝ) = 1 := by
      push_cast
      linarith
    have h6 : 2 * n = 1 := by exact_mod_cast h5
    omega
  exact ⟨ha, hb, hc, hd⟩
