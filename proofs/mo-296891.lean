import OMAStatements.S_mo_296891
import Mathlib

/-!
The statement is false. If `U` is an invariant complement of `W₀ = k × 0`, write
`(0, 1) = y + z` with `y ∈ W₀`, `z ∈ U`; then `z.2 = 1` and `ρ(1) z - z = (z.2, 0) = (1, 0)`
lies in `U ∩ W₀ = 0`, a contradiction.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_296891.main) := by
  rintro ⟨k, _, U, hc, hinv⟩
  have hmem : ((0 : k), (1 : k)) ∈ OMA.S_mo_296891.weightSubspace k ⊔ U := by
    rw [hc.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hmem
  have hy2 : y.2 = 0 := hy
  have hz2 : z.2 = 1 := by simpa [hy2] using congrArg Prod.snd hyz
  have hz1 := hinv 1 z hz
  have e1 : (OMA.S_mo_296891.unipotentAct k 1 z - z).1 = z.2 := by
    change z.1 + ((1 : ℤ) : k) * z.2 - z.1 = z.2
    simp
  have e2 : (OMA.S_mo_296891.unipotentAct k 1 z - z).2 = 0 := by
    change z.2 - z.2 = 0
    simp
  have h0 := Submodule.disjoint_def.1 hc.disjoint _
    (show OMA.S_mo_296891.unipotentAct k 1 z - z ∈ OMA.S_mo_296891.weightSubspace k from e2)
    (U.sub_mem hz1 hz)
  have h3 := congrArg Prod.fst h0
  rw [e1, hz2, Prod.fst_zero] at h3
  exact one_ne_zero h3
