import OMAStatements.S_mo_435681
import Mathlib

/-!
The factor k(g, x) = r(gx)⁻¹ g r(x) satisfies k(gh, x) = k(g, hx) k(h, x), which gives the cocycle
identity after applying c. Elements of H fix the identity coset and r 1 = 1, so k(h, 1) = h.
For a cocycle F with the same restriction, b(x) := F (r x) 1 works: decompose g r(x) = r(gx) k(g, x)
and apply the cocycle identity of F twice at the identity coset.
-/

theorem OMA.solution : type_of% @OMA.S_mo_435681.main := by
  intro G _ H r hr hr1 c f
  have hv : ∀ g x, ((OMA.S_mo_435681.factor r hr g x : H) : G) = (r (g • x))⁻¹ * (g * r x) :=
    fun _ _ => rfl
  have hk : ∀ g h x, OMA.S_mo_435681.factor r hr (g * h) x
      = OMA.S_mo_435681.factor r hr g (h • x) * OMA.S_mo_435681.factor r hr h x := by
    intro g h x
    apply Subtype.ext
    simp only [Subgroup.coe_mul, hv, mul_smul]
    group
  have e : ∀ h : H, (h : G) • ((1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H) := by
    intro h
    show (((h : G) * 1 : G) : G ⧸ H) = ((1 : G) : G ⧸ H)
    apply QuotientGroup.eq.mpr
    rw [mul_one, mul_one]
    exact H.inv_mem h.2
  have hx : ∀ x : G ⧸ H, r x • ((1 : G) : G ⧸ H) = x := by
    intro x
    show ((r x * 1 : G) : G ⧸ H) = x
    rw [mul_one, hr]
  refine ⟨?_, ?_, ?_⟩
  · intro g h x
    simp only [f]
    rw [hk, map_mul, toAdd_mul]
  · intro h
    have hh : OMA.S_mo_435681.factor r hr (h : G) ((1 : G) : G ⧸ H) = h := by
      apply Subtype.ext
      rw [hv, e, hr1, inv_one, one_mul, mul_one]
    simp only [f]
    rw [hh]
  · intro F hF hF1
    refine ⟨fun x => F (r x) ((1 : G) : G ⧸ H), fun g x => ?_⟩
    show F g x = Multiplicative.toAdd (c (OMA.S_mo_435681.factor r hr g x))
      + F (r (g • x)) ((1 : G) : G ⧸ H) - F (r x) ((1 : G) : G ⧸ H)
    have h1 := hF g (r x) ((1 : G) : G ⧸ H)
    rw [hx] at h1
    have h2 : g * r x = r (g • x) * (OMA.S_mo_435681.factor r hr g x : G) := by
      rw [hv]
      group
    have h3 := hF (r (g • x)) (OMA.S_mo_435681.factor r hr g x) ((1 : G) : G ⧸ H)
    rw [e, hF1, ← h2] at h3
    omega
