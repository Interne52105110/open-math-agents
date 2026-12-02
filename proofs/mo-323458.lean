import OMAStatements.S_mo_323458
import Mathlib

/-!
The identity component of `G` is closed under products and inverses, by continuity of the
translations and of inversion. Its image under `q` is connected and open, and its complement is a
union of translates of it, so it is also closed and equals the identity component of `H`. Hence
`q g` lies in that component exactly when `q g = q c` with `c` in the identity component of `G`,
that is when `c⁻¹ g` lies in the kernel `Z`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_323458.main := by
  intro G H _ _ _ _ q Z _ hker _ hq hopen hG0 hmulG hinvG hmulH g
  have hmul : ∀ a ∈ connectedComponent (1 : G), ∀ b ∈ connectedComponent (1 : G),
      a * b ∈ connectedComponent (1 : G) := by
    intro a ha b hb
    have hconn : IsPreconnected ((fun x : G => a * x) '' connectedComponent (1 : G)) :=
      isPreconnected_connectedComponent.image _ (hmulG a).continuousOn
    have ha' : a ∈ (fun x : G => a * x) '' connectedComponent (1 : G) :=
      ⟨1, mem_connectedComponent, mul_one a⟩
    have hsub := hconn.subset_connectedComponent ha'
    rw [← connectedComponent_eq ha] at hsub
    exact hsub ⟨b, hb, rfl⟩
  have hinv : ∀ a ∈ connectedComponent (1 : G), a⁻¹ ∈ connectedComponent (1 : G) := by
    intro a ha
    have hconn : IsPreconnected ((fun x : G => x⁻¹) '' connectedComponent (1 : G)) :=
      isPreconnected_connectedComponent.image _ hinvG.continuousOn
    have h1 : (1 : G) ∈ (fun x : G => x⁻¹) '' connectedComponent (1 : G) :=
      ⟨1, mem_connectedComponent, inv_one⟩
    exact hconn.subset_connectedComponent h1 ⟨a, ha, rfl⟩
  have hK1 : (1 : H) ∈ q '' connectedComponent (1 : G) :=
    ⟨1, mem_connectedComponent, map_one q⟩
  have hKsub : q '' connectedComponent (1 : G) ⊆ connectedComponent (1 : H) :=
    (isPreconnected_connectedComponent.image _ hq.continuousOn).subset_connectedComponent hK1
  have hKopen : IsOpen (q '' connectedComponent (1 : G)) := hopen _ hG0
  have hKclosed : IsClosed (q '' connectedComponent (1 : G)) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro h hh
    refine ⟨(fun x : H => h⁻¹ * x) ⁻¹' (q '' connectedComponent (1 : G)), ?_,
      hKopen.preimage (hmulH h⁻¹), ?_⟩
    · intro y hy hyK
      obtain ⟨a, ha, hqa⟩ := hy
      obtain ⟨b, hb, hqb⟩ := hyK
      have hqa' : q a = h⁻¹ * y := hqa
      apply hh
      refine ⟨b * a⁻¹, hmul b hb a⁻¹ (hinv a ha), ?_⟩
      rw [map_mul, map_inv, hqa', hqb, mul_inv_rev, inv_inv, mul_inv_cancel_left]
    · change h⁻¹ * h ∈ q '' connectedComponent (1 : G)
      rw [inv_mul_cancel]
      exact hK1
  have hH0 : connectedComponent (1 : H) ⊆ q '' connectedComponent (1 : G) :=
    IsClopen.connectedComponent_subset
      (⟨hKclosed, hKopen⟩ : IsClopen (q '' connectedComponent (1 : G))) hK1
  constructor
  · intro hg
    obtain ⟨c, hc, hqc⟩ := hH0 hg
    refine ⟨c, hc, c⁻¹ * g, ?_, (mul_inv_cancel_left c g).symm⟩
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hqc, inv_mul_cancel]
  · rintro ⟨c, hc, z, hz, rfl⟩
    rw [← hker, MonoidHom.mem_ker] at hz
    rw [map_mul, hz, mul_one]
    exact hKsub ⟨c, hc, rfl⟩
