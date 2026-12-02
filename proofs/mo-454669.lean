import OMAStatements.S_mo_454669
import Mathlib

/-!
If H is normal in K and the condition holds for the pair (H, K) with witness L, then every
intersection of K with a conjugate of L equals H, so any element n conjugating K into itself
conjugates H = K ⊓ L into K ⊓ n L n⁻¹ = H. Apply this to K = the normalizer of H inside a Sylow
subgroup P: the normalizer of K in P then normalizes H, hence lies in K. Since P is a finite
p-group it is nilpotent and satisfies the normalizer condition, so K is all of P, that is, H is
normal in P.
-/

open scoped Pointwise in
private lemma mo_454669_key {G : Type*} [Group G]
    (hyp : ∀ H K : Subgroup G, H ≤ K → ∃ L : Subgroup G, ∀ g : G, ∃ k ∈ K,
        K ⊓ (MulAut.conj g • L) = MulAut.conj k • H)
    (H K : Subgroup G) (hHK : H ≤ K) (hn : ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H)
    (n : G) (hnK : ∀ g ∈ K, n * g * n⁻¹ ∈ K) (h : G) (hh : h ∈ H) : n * h * n⁻¹ ∈ H := by
  obtain ⟨L, hL⟩ := hyp H K hHK
  have hhL : h ∈ L := by
    obtain ⟨k, hk, e⟩ := hL 1
    have h1 : h ∈ MulAut.conj k • H := by
      rw [Subgroup.mem_smul_pointwise_iff_exists]
      refine ⟨k⁻¹ * h * (k⁻¹)⁻¹, hn k⁻¹ (inv_mem hk) h hh, ?_⟩
      show k * (k⁻¹ * h * (k⁻¹)⁻¹) * k⁻¹ = h
      group
    rw [← e] at h1
    obtain ⟨s, hs, hs'⟩ :=
      (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mp (Subgroup.mem_inf.mp h1).2
    have hs'' : 1 * s * (1 : G)⁻¹ = h := hs'
    rw [one_mul, inv_one, mul_one] at hs''
    rw [← hs'']
    exact hs
  obtain ⟨k, hk, e⟩ := hL n
  have h2 : n * h * n⁻¹ ∈ K ⊓ (MulAut.conj n • L) := by
    refine Subgroup.mem_inf.mpr ⟨hnK h (hHK hh), ?_⟩
    rw [Subgroup.mem_smul_pointwise_iff_exists]
    exact ⟨h, hhL, rfl⟩
  rw [e] at h2
  obtain ⟨s, hs, hs'⟩ := (Subgroup.mem_smul_pointwise_iff_exists _ _ _).mp h2
  have hs'' : k * s * k⁻¹ = n * h * n⁻¹ := hs'
  rw [← hs'']
  exact hn k hk s hs

open scoped Pointwise in
private lemma mo_454669_main {G : Type*} [Group G] [Finite G]
    (hyp : ∀ H K : Subgroup G, H ≤ K → ∃ L : Subgroup G, ∀ g : G, ∃ k ∈ K,
        K ⊓ (MulAut.conj g • L) = MulAut.conj k • H)
    (p : ℕ) [Fact p.Prime] (Q : Subgroup G) (hQ : IsPGroup p Q) (H : Subgroup G)
    (hHQ : H ≤ Q) : ∀ x ∈ Q, ∀ h ∈ H, x * h * x⁻¹ ∈ H := by
  obtain ⟨K, hKdef⟩ : ∃ K : Subgroup G, K = Q ⊓ Subgroup.normalizer (H : Set G) := ⟨_, rfl⟩
  have hK : ∀ g, g ∈ K ↔ g ∈ Q ∧ g ∈ Subgroup.normalizer (H : Set G) := by
    intro g
    rw [hKdef]
    exact Subgroup.mem_inf
  have hHK : H ≤ K := fun g hg => (hK g).mpr ⟨hHQ hg, Subgroup.le_normalizer hg⟩
  have hnorm : ∀ k ∈ K, ∀ h ∈ H, k * h * k⁻¹ ∈ H :=
    fun k hk h hh => (Subgroup.mem_normalizer_iff.mp ((hK k).mp hk).2 h).mp hh
  have hNC : NormalizerCondition Q := @Group.normalizerCondition_of_isNilpotent _ _ hQ.isNilpotent
  have hconj : ∀ y : Q, y ∈ Subgroup.normalizer ((K.subgroupOf Q : Subgroup Q) : Set Q) →
      ∀ g ∈ K, (y : G) * g * (y : G)⁻¹ ∈ K := by
    intro y hy g hg
    have hgQ : g ∈ Q := ((hK g).mp hg).1
    have h1 : (⟨g, hgQ⟩ : Q) ∈ K.subgroupOf Q := Subgroup.mem_subgroupOf.mpr hg
    have h2 := (Subgroup.mem_normalizer_iff.mp hy ⟨g, hgQ⟩).mp h1
    exact Subgroup.mem_subgroupOf.mp h2
  have hnH : ∀ y : Q, y ∈ Subgroup.normalizer ((K.subgroupOf Q : Subgroup Q) : Set Q) →
      ∀ h ∈ H, (y : G) * h * (y : G)⁻¹ ∈ H :=
    fun y hy => mo_454669_key hyp H K hHK hnorm (y : G) (hconj y hy)
  have hle : Subgroup.normalizer ((K.subgroupOf Q : Subgroup Q) : Set Q) ≤ K.subgroupOf Q := by
    intro y hy
    rw [Subgroup.mem_subgroupOf, hK]
    refine ⟨y.2, Subgroup.mem_normalizer_iff.mpr (fun h => ⟨hnH y hy h, fun hh => ?_⟩)⟩
    have h2 : (y : G)⁻¹ * ((y : G) * h * (y : G)⁻¹) * ((y : G)⁻¹)⁻¹ ∈ H :=
      hnH y⁻¹ (inv_mem hy) _ hh
    have e : (y : G)⁻¹ * ((y : G) * h * (y : G)⁻¹) * ((y : G)⁻¹)⁻¹ = h := by group
    rw [e] at h2
    exact h2
  have htop : K.subgroupOf Q = ⊤ := by
    by_contra hne
    exact lt_irrefl _ (lt_of_lt_of_le (hNC _ (lt_top_iff_ne_top.mpr hne)) hle)
  intro x hx h hh
  have h3 : (⟨x, hx⟩ : Q) ∈ K.subgroupOf Q := by
    rw [htop]
    exact Subgroup.mem_top _
  exact hnorm x (Subgroup.mem_subgroupOf.mp h3) h hh

theorem OMA.solution : type_of% @OMA.S_mo_454669.main := by
  intro G _ _ hyp p _ P H hHP
  exact mo_454669_main hyp p (P : Subgroup G) P.isPGroup' H hHP
