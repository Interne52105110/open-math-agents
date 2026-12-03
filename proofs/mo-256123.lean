import OMAStatements.S_mo_256123
import Mathlib

/-!
A linear map `h : R ⧸ I → R` is determined by `b = h [1]`, with `h [x] = x * b`, and `x * b = 0`
for `x ∈ I`; conversely every such `b` gives a map.

If maps to `R ⧸ I` are separated by maps to `R` and `a ∉ I`, apply this to `r ↦ [r * a]` and `0`
on `M = R`: some `h` does not kill `[a]`, so `b = h [1]` kills `I` but `a * b ≠ 0`.

Conversely, if `f m ≠ g m`, write `f m - g m = [a]` with `a ∉ I`; the hypothesis gives `b` with
`I * b = 0` and `a * b ≠ 0`, and the map `[x] ↦ x * b` separates `f` and `g`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_256123.main := by
  intro R _
  constructor
  · intro H I a
    constructor
    · intro ha b hb
      exact hb a ha
    · intro hab
      by_contra ha
      have key : ∀ (h : (R ⧸ (I : Submodule R R)) →ₗ[R] R) (x : R),
          h (I.mkQ x) = x * h (I.mkQ 1) := by
        intro h x
        have h3 : I.mkQ x = x • I.mkQ 1 := by
          have h4 := map_smul I.mkQ x (1 : R)
          rwa [smul_eq_mul, mul_one] at h4
        rw [h3, map_smul, smul_eq_mul]
      obtain ⟨f, hf⟩ : ∃ f : R →ₗ[R] R ⧸ (I : Submodule R R), ∀ r, f r = I.mkQ (r * a) :=
        ⟨I.mkQ.comp (LinearMap.toSpanSingleton R R a), fun r => rfl⟩
      have hne : f ≠ 0 := by
        intro h0
        have h1 : I.mkQ (1 * a) = 0 := by
          rw [← hf 1, h0, LinearMap.zero_apply]
        rw [one_mul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
        exact ha h1
      obtain ⟨h, hh⟩ := H I R f 0 hne
      apply hh
      have hI : ∀ x ∈ I, x * h (I.mkQ 1) = 0 := by
        intro x hx
        rw [← key h x]
        have h0 : I.mkQ x = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          exact hx
        rw [h0, map_zero]
      have hab' : a * h (I.mkQ 1) = 0 := hab _ hI
      apply LinearMap.ext
      intro r
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hf r, key h (r * a), mul_assoc, hab',
        mul_zero, LinearMap.zero_apply, map_zero]
  · intro A I M _ _ f g hfg
    obtain ⟨m, hm⟩ := DFunLike.ne_iff.mp hfg
    obtain ⟨a, ha⟩ := Submodule.mkQ_surjective I (f m - g m)
    have haI : a ∉ I := by
      intro h
      apply hm
      have h0 : I.mkQ a = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact h
      rw [h0] at ha
      exact sub_eq_zero.mp ha.symm
    have hex : ∃ b : R, (∀ x ∈ I, x * b = 0) ∧ a * b ≠ 0 := by
      by_contra hno
      apply haI
      rw [A I a]
      intro b hb
      by_contra hab
      exact hno ⟨b, hb, hab⟩
    obtain ⟨b, hb, hab⟩ := hex
    have hker : (I : Submodule R R) ≤ LinearMap.ker (LinearMap.toSpanSingleton R R b) := by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, smul_eq_mul]
      exact hb x hx
    refine ⟨Submodule.liftQ I (LinearMap.toSpanSingleton R R b) hker, fun heq => ?_⟩
    have h1 := congrArg (fun φ => φ m) heq
    simp only [LinearMap.comp_apply] at h1
    have h2 : Submodule.liftQ I (LinearMap.toSpanSingleton R R b) hker (f m - g m) = 0 := by
      rw [map_sub, h1, sub_self]
    rw [← ha, Submodule.mkQ_apply, Submodule.liftQ_apply, LinearMap.toSpanSingleton_apply,
      smul_eq_mul] at h2
    exact hab h2
