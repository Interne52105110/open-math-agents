import OMAStatements.S_arxiv_2506_06932
import Mathlib

/-!
Multiplication by `p` is a linear bijection from `p^m M` onto `p^(m+1) M` (it is injective because `p`
is not a zero divisor of `ℤ_[p]`). It maps `p^(m+1) M` onto `p^(m+2) M`, so it induces a linear
equivalence of the quotients, which sends the class of `A` to the class of `p • A`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2506_06932.main := by
  intro p _ d m
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hmem : ∀ (k : ℕ) (x : Matrix d d ℤ_[p]),
      x ∈ OMA.S_arxiv_2506_06932.lattice p d k ↔ ∃ y, (p : ℤ_[p]) ^ k • y = x := by
    intro k x
    exact LinearMap.mem_range
  have cancel : ∀ x y : Matrix d d ℤ_[p], (p : ℤ_[p]) • x = (p : ℤ_[p]) • y → x = y := by
    intro x y h
    ext i j
    have h2 := congrArg (fun M : Matrix d d ℤ_[p] => M i j) h
    simp only [Matrix.smul_apply, smul_eq_mul] at h2
    exact mul_left_cancel₀ hp h2
  let φ : OMA.S_arxiv_2506_06932.lattice p d m →ₗ[ℤ_[p]]
      OMA.S_arxiv_2506_06932.lattice p d (m + 1) :=
    LinearMap.codRestrict (OMA.S_arxiv_2506_06932.lattice p d (m + 1))
      (((p : ℤ_[p]) • LinearMap.id).comp (OMA.S_arxiv_2506_06932.lattice p d m).subtype)
      (by
        intro c
        obtain ⟨y, hy⟩ := (hmem m _).1 c.2
        refine (hmem (m + 1) _).2 ⟨y, ?_⟩
        show (p : ℤ_[p]) ^ (m + 1) • y = (p : ℤ_[p]) • c.val
        rw [← hy, pow_succ', mul_smul])
  have hφ : ∀ A, (φ A).val = (p : ℤ_[p]) • A.val := fun _ => rfl
  have inj : Function.Injective φ := by
    intro a b h
    apply Subtype.ext
    apply cancel
    rw [← hφ, ← hφ, h]
  have surj : Function.Surjective φ := by
    intro B
    obtain ⟨y, hy⟩ := (hmem _ _).1 B.2
    refine ⟨⟨(p : ℤ_[p]) ^ m • y, (hmem m _).2 ⟨y, rfl⟩⟩, Subtype.ext ?_⟩
    rw [hφ, ← hy, pow_succ', mul_smul]
  let e0 := LinearEquiv.ofBijective φ ⟨inj, surj⟩
  have he0 : ∀ A, e0 A = φ A := fun _ => rfl
  have hmap : (OMA.S_arxiv_2506_06932.nextLattice p d m).map
      (e0 : OMA.S_arxiv_2506_06932.lattice p d m →ₗ[ℤ_[p]]
        OMA.S_arxiv_2506_06932.lattice p d (m + 1)) =
      OMA.S_arxiv_2506_06932.nextLattice p d (m + 1) := by
    ext B
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨y, hy⟩ := (hmem (m + 1) A.val).1 hA
      show (φ A).val ∈ OMA.S_arxiv_2506_06932.lattice p d (m + 1 + 1)
      refine (hmem _ _).2 ⟨y, ?_⟩
      rw [hφ, ← hy, pow_succ' _ (m + 1), mul_smul]
    · intro hB
      obtain ⟨A, rfl⟩ := surj B
      refine ⟨A, ?_, he0 A⟩
      obtain ⟨y, hy⟩ := (hmem (m + 1 + 1) (φ A).val).1 hB
      show A.val ∈ OMA.S_arxiv_2506_06932.lattice p d (m + 1)
      refine (hmem _ _).2 ⟨y, cancel _ _ ?_⟩
      rw [← hφ, ← hy, pow_succ' _ (m + 1), mul_smul]
  refine ⟨Submodule.Quotient.equiv _ _ e0 hmap, ?_⟩
  intro A B hAB
  rw [Submodule.Quotient.equiv_apply, Submodule.mapQ_apply]
  congr 1
  apply Subtype.ext
  rw [hAB]
  rfl
