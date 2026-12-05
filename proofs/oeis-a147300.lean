import OMAStatements.S_oeis_a147300
import Mathlib

/-!
The value `a n` is the residue mod `n` of the minimal key, i.e. the parameter `m₀` attaining it.
Minimality of the key gives minimality of the radical and the tie-break; symmetry `m ↦ n - m`
gives `m₀ ≤ n / 2`. For even `n = 2c` the radical is at least `rad n`, attained at `c`, and
equality of radicals of nested prime supports forces equality of supports.
-/

open OMA.S_oeis_a147300 in
theorem OMA.solution : type_of% @OMA.S_oeis_a147300.main := by
  intro n hn
  have hkey : ∃ m₀, (1 ≤ m₀ ∧ m₀ < n) ∧ a n = m₀ ∧
      ∀ m, 1 ≤ m → m < n → key n m₀ ≤ key n m := by
    have hs : (Finset.Icc 1 (n - 1)).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
    obtain ⟨m₀, hm₀, hM⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hs.image (key n)))
    rw [Finset.mem_Icc] at hm₀
    refine ⟨m₀, ⟨hm₀.1, by omega⟩, ?_, fun m h1 h2 => ?_⟩
    · simp only [a, dif_pos hn]
      rw [← hM]
      unfold key
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    · rw [hM]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr ⟨h1, by omega⟩))
  obtain ⟨m₀, ⟨h1, h2⟩, ha, hmin⟩ := hkey
  rw [ha]
  have hR : ∀ m, 0 < m → m < n → rad (m₀ * n * (n - m₀)) ≤ rad (m * n * (n - m)) := by
    intro m hm1 hm2
    have h := hmin m hm1 hm2
    unfold key at h
    by_contra hc
    rw [not_le] at hc
    have h3 : (rad (m * n * (n - m)) + 1) * n ≤ rad (m₀ * n * (n - m₀)) * n :=
      Nat.mul_le_mul_right n hc
    rw [Nat.add_mul, Nat.one_mul] at h3
    omega
  have hT : ∀ m, 0 < m → m < n → rad (m * n * (n - m)) = rad (m₀ * n * (n - m₀)) → m₀ ≤ m := by
    intro m hm1 hm2 he
    have h := hmin m hm1 hm2
    unfold key at h
    rw [he] at h
    omega
  have hsym : rad ((n - m₀) * n * (n - (n - m₀))) = rad (m₀ * n * (n - m₀)) := by
    rw [Nat.sub_sub_self h2.le]
    congr 1
    ring
  have h4 : m₀ ≤ n - m₀ := hT (n - m₀) (by omega) (by omega) hsym
  have hPF : ∀ m, 0 < m → m < n →
      (m * n * (n - m)).primeFactors = m.primeFactors ∪ n.primeFactors ∪ (n - m).primeFactors := by
    intro m hm1 hm2
    rw [Nat.primeFactors_mul (Nat.mul_ne_zero (by omega) (by omega)) (by omega),
      Nat.primeFactors_mul (by omega) (by omega)]
  have hsub : ∀ m, 0 < m → m < n → n.primeFactors ⊆ (m * n * (n - m)).primeFactors := by
    intro m hm1 hm2
    rw [hPF m hm1 hm2]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  have hP : ∀ x y : ℕ, x.primeFactors ⊆ y.primeFactors → rad x ≤ rad y := by
    intro x y hxy
    unfold rad
    exact Finset.prod_le_prod_of_subset_of_one_le' hxy
      (fun p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)
  have hQ : ∀ x y : ℕ, x.primeFactors ⊆ y.primeFactors → rad x = rad y →
      y.primeFactors ⊆ x.primeFactors := by
    intro x y hxy he
    unfold rad at he
    have hsd := Finset.prod_sdiff hxy (f := id)
    rw [← he] at hsd
    have hpos : 0 < ∏ p ∈ x.primeFactors, id p :=
      Finset.prod_pos (fun p hp => Nat.pos_of_mem_primeFactors hp)
    have hone : ∏ p ∈ y.primeFactors \ x.primeFactors, id p = 1 :=
      Nat.eq_of_mul_eq_mul_right hpos (hsd.trans (Nat.one_mul _).symm)
    intro p hp
    by_contra hpx
    have hd := Finset.dvd_prod_of_mem id (Finset.mem_sdiff.mpr ⟨hp, hpx⟩)
    rw [hone] at hd
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.dvd_one.mp hd)
  refine ⟨by omega, h2, hR, hT, by omega, fun hev => ?_⟩
  obtain ⟨c, hc⟩ := hev
  have hc1 : 0 < c := by omega
  have hc2 : c < n := by omega
  have hRc : rad (c * n * (n - c)) = rad n := by
    have hcn : c.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono ⟨2, by omega⟩ (by omega)
    unfold rad
    rw [hPF c hc1 hc2, (show n - c = c by omega), Finset.union_eq_right.mpr hcn,
      Finset.union_eq_left.mpr hcn]
  have h5a : rad (m₀ * n * (n - m₀)) = rad n :=
    le_antisymm ((hR c hc1 hc2).trans hRc.le) (hP _ _ (hsub m₀ (by omega) h2))
  refine ⟨h5a, fun m hm1 hm2 => ?_⟩
  rw [h5a]
  constructor
  · intro he
    have hs := hQ n (m * n * (n - m)) (hsub m hm1 hm2) he.symm
    rw [hPF m hm1 hm2] at hs
    exact ⟨Finset.subset_union_left.trans (Finset.subset_union_left.trans hs),
      Finset.subset_union_right.trans hs⟩
  · rintro ⟨hA, hB⟩
    unfold rad
    rw [hPF m hm1 hm2, Finset.union_eq_right.mpr hA, Finset.union_eq_left.mpr hB]
