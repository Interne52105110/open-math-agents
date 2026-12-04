import OMAStatements.S_mo_335567
import Mathlib

/-! Write `x = n * m * k` with the first decomposition and `n = a * u` with `a ∈ N`, `u ∈ N₁ ∩ M`.
Then `x = a * (u * m) * k` is a decomposition of the second kind, and the character is trivial
on `u`, so both heights are given by the character at `m`. -/

theorem OMA.solution : type_of% @OMA.S_mo_335567.main := by
  intro G _ N₁ M₁ N M K hM nested iwasawa X₁ X _ _ restrict χ₁ χ restriction unipotent H₁ H
    height₁ height x
  obtain ⟨n, hn, m, hm, k, hk, rfl⟩ := iwasawa x
  obtain ⟨a, ha, u, hu, huM, rfl⟩ := nested n hn
  ext c
  rw [AddMonoidHom.comp_apply, height₁ (a * u) hn m hm k hk (restrict c), restriction c m hm]
  have e : a * u * m * k = a * (u * m) * k := by rw [mul_assoc a u m]
  rw [e, height a ha (u * m) (M.mul_mem huM (hM hm)) k hk c]
  have e2 : (⟨u * m, M.mul_mem huM (hM hm)⟩ : M) = ⟨u, huM⟩ * ⟨m, hM hm⟩ := rfl
  rw [e2, map_mul, unipotent c u huM hu, one_mul]
