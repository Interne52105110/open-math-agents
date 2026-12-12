import OMAStatements.S_mo_440030
import Mathlib

/-!
The addition map sends `(u mod P, v mod Q)` to `(u, v) mod L`, so it is surjective.
The map `L → ker`, `l ↦ (l.1 mod P, l.2 mod Q)` is surjective (an element of the kernel
is represented by a pair lying in `L`) and its kernel is exactly the split lattice
`P × Q` inside `L`; the first isomorphism theorem gives the iso, and the cardinality
statement follows since the index is the cardinality of the quotient.
-/

theorem OMA.solution : type_of% @OMA.S_mo_440030.main := by
  intro L
  have hadd : ∀ u v : ℂ, OMA.S_mo_440030.addition L
      ((QuotientAddGroup.mk u : ℂ ⧸ OMA.S_mo_440030.P L),
        (QuotientAddGroup.mk v : ℂ ⧸ OMA.S_mo_440030.Q L)) =
      (QuotientAddGroup.mk ((u, v) : ℂ × ℂ) : (ℂ × ℂ) ⧸ L) := by
    intro u v
    show (QuotientAddGroup.mk ((u, 0) : ℂ × ℂ) : (ℂ × ℂ) ⧸ L) +
      QuotientAddGroup.mk ((0, v) : ℂ × ℂ) = _
    rw [← QuotientAddGroup.mk_add, Prod.mk_add_mk, add_zero, zero_add]
  have hsurj : Function.Surjective (OMA.S_mo_440030.addition L) := by
    intro z
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective z
    exact ⟨_, hadd z.1 z.2⟩
  let φ0 : L →+ (ℂ ⧸ OMA.S_mo_440030.P L) × (ℂ ⧸ OMA.S_mo_440030.Q L) :=
    ((QuotientAddGroup.mk' (OMA.S_mo_440030.P L)).prodMap
      (QuotientAddGroup.mk' (OMA.S_mo_440030.Q L))).comp L.subtype
  have hφ0 : ∀ l : L, φ0 l ∈ (OMA.S_mo_440030.addition L).ker := by
    intro l
    rw [AddMonoidHom.mem_ker]
    show OMA.S_mo_440030.addition L
      ((QuotientAddGroup.mk l.1.1 : ℂ ⧸ OMA.S_mo_440030.P L),
        (QuotientAddGroup.mk l.1.2 : ℂ ⧸ OMA.S_mo_440030.Q L)) = 0
    rw [hadd, QuotientAddGroup.eq_zero_iff]
    exact l.2
  let φ : L →+ (OMA.S_mo_440030.addition L).ker := φ0.codRestrict _ hφ0
  have hφsurj : Function.Surjective φ := by
    rintro ⟨⟨a, b⟩, hw⟩
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective b
    have hw' := hw
    rw [AddMonoidHom.mem_ker, hadd, QuotientAddGroup.eq_zero_iff] at hw'
    exact ⟨⟨(u, v), hw'⟩, rfl⟩
  have hker : φ.ker = OMA.S_mo_440030.splitPeriods L := by
    ext l
    rw [AddMonoidHom.mem_ker]
    constructor
    · intro h
      have h' := congrArg Subtype.val h
      change ((QuotientAddGroup.mk l.1.1 : ℂ ⧸ OMA.S_mo_440030.P L),
        (QuotientAddGroup.mk l.1.2 : ℂ ⧸ OMA.S_mo_440030.Q L)) = 0 at h'
      rw [Prod.mk_eq_zero, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff] at h'
      exact h'
    · intro h
      obtain ⟨h1, h2⟩ := h
      have h1' : l.1.1 ∈ OMA.S_mo_440030.P L := h1
      have h2' : l.1.2 ∈ OMA.S_mo_440030.Q L := h2
      apply Subtype.ext
      show ((QuotientAddGroup.mk l.1.1 : ℂ ⧸ OMA.S_mo_440030.P L),
        (QuotientAddGroup.mk l.1.2 : ℂ ⧸ OMA.S_mo_440030.Q L)) = (0, 0)
      rw [(QuotientAddGroup.eq_zero_iff _).2 h1', (QuotientAddGroup.eq_zero_iff _).2 h2']
  let e : (L ⧸ OMA.S_mo_440030.splitPeriods L) ≃+ (OMA.S_mo_440030.addition L).ker :=
    (QuotientAddGroup.quotientAddEquivOfEq hker.symm).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective φ hφsurj)
  have hcard : Nat.card (OMA.S_mo_440030.addition L).ker =
      (OMA.S_mo_440030.splitPeriods L).index := by
    rw [AddSubgroup.index, Nat.card_congr e.toEquiv]
  refine ⟨hsurj, ⟨e.symm⟩, ?_⟩
  intro d
  rw [hcard]
