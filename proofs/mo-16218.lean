import OMAStatements.S_mo_16218
import Mathlib

/-!
Let `B = End_A(T)`. Extending `a ↦ a • t` along `i` gives `g ∈ B` with `g (i 1) = t`, so `T` is
cyclic over `B` with generator `i 1`. If `T` is `B`-projective, the surjection `B → T`,
`g ↦ g (i 1)`, has a `B`-linear section `s`; then `φ = s (i 1)` satisfies `φ (i 1) = i 1` and
`h ∘ φ = 0` whenever `h ∘ i = 0`. Applying this to the components of `d` puts the range of `φ`
inside `ker d = range i`, so `φ = i ∘ r` and `r` is a retraction of `i`. Conversely a retraction
`r` gives the `B`-linear map `t ↦ (x ↦ r x • t)` from `T` to `B`, a section of `B → T`, so `T`
is a summand of `B`. Finally `A` is a summand of some `T ^ n` iff `i` splits: one direction with
`n = 1`, the other by extending the components of `j` along `i`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_16218.main := by
  intro A _ T _ _ i m d hi hrd hext
  have cyc : ∀ t : T, ∃ g : Module.End A T, g (i 1) = t := by
    intro t
    obtain ⟨g, hg⟩ := hext T LinearMap.id LinearMap.id (LinearMap.id_comp _)
      (LinearMap.toSpanSingleton A T t)
    exact ⟨g, by simpa using LinearMap.congr_fun hg 1⟩
  have hdi : ∀ a, d (i a) = 0 := fun a => by
    have h : i a ∈ LinearMap.ker d := hrd ▸ LinearMap.mem_range_self i a
    exact LinearMap.mem_ker.mp h
  have split_iff : Module.Projective (Module.End A T) T ↔
      ∃ r : T →ₗ[A] A, r.comp i = LinearMap.id := by
    constructor
    · intro hP
      have hπ : Function.Surjective (LinearMap.toSpanSingleton (Module.End A T) T (i 1)) :=
        fun t => by
          obtain ⟨g, hg⟩ := cyc t
          exact ⟨g, by simp [hg]⟩
      obtain ⟨s, hs⟩ := Module.projective_lifting_property
        (LinearMap.toSpanSingleton (Module.End A T) T (i 1)) LinearMap.id hπ
      have hφ : s (i 1) (i 1) = i 1 := by simpa using LinearMap.congr_fun hs (i 1)
      have hkill : ∀ h : Module.End A T, h.comp i = 0 → h * s (i 1) = 0 := by
        intro h hh
        have h0 : h (i 1) = 0 := by simpa using LinearMap.congr_fun hh 1
        rw [← smul_eq_mul, ← s.map_smul, Module.End.smul_def, h0, map_zero]
      have hrange : ∀ x, s (i 1) x ∈ LinearMap.range i := by
        intro x
        rw [hrd, LinearMap.mem_ker]
        funext k
        have hk : ((LinearMap.proj k).comp d) * s (i 1) = 0 :=
          hkill _ (LinearMap.ext fun a => by simp [hdi])
        simpa using LinearMap.congr_fun hk x
      let r : T →ₗ[A] A := (LinearEquiv.ofInjective i hi).symm.toLinearMap.comp
        ((s (i 1)).codRestrict (LinearMap.range i) hrange)
      have hir : ∀ x, i (r x) = s (i 1) x := fun x => by
        have h := congrArg Subtype.val ((LinearEquiv.ofInjective i hi).apply_symm_apply
          ((s (i 1)).codRestrict (LinearMap.range i) hrange x))
        rw [LinearEquiv.ofInjective_apply] at h
        exact h
      refine ⟨r, LinearMap.ext_ring ?_⟩
      show r (i 1) = 1
      apply hi
      rw [hir]
      exact hφ
    · rintro ⟨r, hr⟩
      have hr1 : r (i 1) = 1 := by simpa using LinearMap.congr_fun hr 1
      let ι : T →ₗ[Module.End A T] Module.End A T :=
        { toFun := fun t => (LinearMap.toSpanSingleton A T t).comp r
          map_add' := fun t t' => by
            ext x
            simp [smul_add]
          map_smul' := fun g t => by
            ext x
            simp }
      refine Module.Projective.of_split ι (LinearMap.toSpanSingleton (Module.End A T) T (i 1)) ?_
      refine LinearMap.ext fun t => ?_
      simp [ι, hr1]
  refine ⟨cyc, split_iff, ?_⟩
  rw [split_iff]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨1, LinearMap.pi fun _ => i, r.comp (LinearMap.proj 0), ?_⟩
    exact LinearMap.ext fun a => by simpa using LinearMap.congr_fun hr a
  · rintro ⟨n, j, p, hpj⟩
    have hg : ∀ k : Fin n, ∃ g : Module.End A T, g.comp i = (LinearMap.proj k).comp j :=
      fun k => hext T LinearMap.id LinearMap.id (LinearMap.id_comp _) _
    choose g hg using hg
    refine ⟨p.comp (LinearMap.pi fun k => g k), ?_⟩
    have hgi : (LinearMap.pi fun k => g k).comp i = j :=
      LinearMap.ext fun a => funext fun k => by simpa using LinearMap.congr_fun (hg k) a
    rw [LinearMap.comp_assoc, hgi, hpj]
