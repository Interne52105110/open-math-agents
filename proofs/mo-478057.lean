import OMAStatements.S_mo_478057
import Mathlib

/-!
The points of G/K whose stabilizer contains L are partitioned by the exact value of the
stabilizer, which lies above L; so mark L K is the sum of exactMark L' K over L' ≥ L, and
Möbius inversion (top form) on the finite subgroup lattice gives dualMark = exactMark.
The stabilizer of gK is the conjugate gKg⁻¹, so exactMark H K is positive iff H is conjugate to K.
-/

theorem OMA.solution : type_of% @OMA.S_mo_478057.main := by
  intro G _ _ H K
  classical
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let _ : LocallyFiniteOrder (Subgroup G) := Fintype.toLocallyFiniteOrder
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
  have hmark : ∀ L : Subgroup G, OMA.S_mo_478057.mark L K =
      ((Finset.univ.filter fun x : G ⧸ K => L ≤ MulAction.stabilizer G x).card : ℤ) :=
    fun _ => rfl
  have hexact : ∀ L : Subgroup G, OMA.S_mo_478057.exactMark L K =
      ((Finset.univ.filter fun x : G ⧸ K => MulAction.stabilizer G x = L).card : ℤ) :=
    fun _ => rfl
  have hpart : ∀ L : Subgroup G, OMA.S_mo_478057.mark L K =
      ∑ L' ∈ Finset.Ici L, OMA.S_mo_478057.exactMark L' K := by
    intro L
    have hc : (Finset.univ.filter fun x : G ⧸ K => L ≤ MulAction.stabilizer G x).card =
        ∑ L' ∈ Finset.Ici L,
          (Finset.univ.filter fun x : G ⧸ K => MulAction.stabilizer G x = L').card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x => MulAction.stabilizer G x)
        (t := Finset.Ici L)]
      · refine Finset.sum_congr rfl fun L' hL' => ?_
        rw [Finset.filter_filter]
        refine congrArg Finset.card (Finset.filter_congr fun x _ => ?_)
        rw [Finset.mem_Ici] at hL'
        constructor
        · exact fun h => h.2
        · intro h
          exact ⟨h ▸ hL', h⟩
      · intro x hx
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        exact Finset.mem_Ici.2 hx.2
    rw [hmark, hc]
    push_cast
    exact Finset.sum_congr rfl fun L' _ => (hexact L').symm
  have hstab : ∀ g : G, MulAction.stabilizer G (QuotientGroup.mk g : G ⧸ K) =
      K.map (MulAut.conj g).toMonoidHom := by
    intro g
    have e : (QuotientGroup.mk g : G ⧸ K) = g • ((1 : G) : G ⧸ K) := by
      rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
    rw [e, MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulAction.stabilizer_quotient]
  have h1 : OMA.S_mo_478057.dualMark H K = OMA.S_mo_478057.exactMark H K := by
    rw [IncidenceAlgebra.moebius_inversion_top (fun L => OMA.S_mo_478057.exactMark L K)
      (fun L => OMA.S_mo_478057.mark L K) hpart H]
    rfl
  refine ⟨h1, ?_⟩
  rw [h1, hexact, Nat.cast_pos, Finset.card_pos, Finset.filter_nonempty_iff]
  constructor
  · rintro ⟨x, -, hx⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact ⟨g, (hstab g).symm.trans hx⟩
  · rintro ⟨g, hg⟩
    exact ⟨(g : G ⧸ K), Finset.mem_univ _, (hstab g).trans hg⟩
