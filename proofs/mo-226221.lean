import OMAStatements.S_mo_226221
import Mathlib

/-!
Write the invariant ideal as `I = (a)` with `a ≠ 0`. Then `σ a = c * a` and `a = c' * σ a`, so `c` is a
unit; by torsion `c ^ n = 1` for some `n > 0`, hence `a ^ n` is a nonzero element of `I` fixed by `σ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_226221.main := by
  intro R _ _ _ htor σ I hI hσI
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
  have ha' : I = Ideal.span {a} := ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    apply hI
    rw [ha', Ideal.span_singleton_eq_bot]
  have haI : a ∈ I := by
    rw [ha']
    exact Ideal.mem_span_singleton_self a
  have h1 : σ a ∈ I := by
    have := Ideal.mem_map_of_mem σ.toRingHom haI
    rw [hσI] at this
    exact this
  rw [ha', Ideal.mem_span_singleton'] at h1
  obtain ⟨c, hc⟩ := h1
  have h2 : a ∈ Ideal.span {σ a} := by
    have : I.map σ.toRingHom = Ideal.span {σ a} := by
      rw [ha', Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe,
        RingEquiv.coe_toRingHom]
    rw [← this, hσI]
    exact haI
  rw [Ideal.mem_span_singleton'] at h2
  obtain ⟨c', hc'⟩ := h2
  have hcc : c' * c = 1 := by
    apply mul_right_cancel₀ ha0
    rw [one_mul, mul_assoc, hc, hc']
  obtain ⟨n, hn, hun⟩ := htor (Units.mkOfMulEqOne c c' (by rw [mul_comm]; exact hcc))
  have hcn : c ^ n = 1 := by
    have := congrArg Units.val hun
    simpa using this
  refine ⟨a ^ n, I.pow_mem_of_mem haI n hn, pow_ne_zero n ha0, ?_⟩
  rw [map_pow, ← hc, mul_pow, hcn, one_mul]
