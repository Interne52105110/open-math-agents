import OMAStatements.S_mo_405605
import Mathlib

/-!
Each reduction lands in a group where every element is killed by a power of p.
On compatible sequences the shift inverts p, and a power of p sends each
sequence into the kernel of evaluation at zero.
-/

open OMA.S_mo_405605 in
theorem OMA.solution : type_of% @OMA.S_mo_405605.main := by
  intro p _ G levels R
  constructor
  · intro _ x n
    let I := Ideal.span {(p : R)} ^ n
    have hn : IsNilpotent (p : R ⧸ I) := by
      refine ⟨n, ?_⟩
      rw [← map_natCast (Ideal.Quotient.mk I), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton (p : R))) n
    obtain ⟨L, _, kill, exhaust⟩ := levels (CommRingCat.of (R ⧸ I)) hn
    obtain ⟨k, hk⟩ := exhaust (reduction p G R n x)
    filter_upwards [Filter.eventually_ge_atTop k] with m hm
    change (reduction p G R n).hom (p ^ m • x) = 0
    rw [map_nsmul, show m = m - k + k by omega, pow_add, mul_smul]
    exact (congrArg (fun z => p ^ (m - k) • z) (kill k _ hk)).trans (smul_zero _)
  · intro h
    obtain ⟨L, _, kill, exhaust⟩ := levels R h
    let shift : cover p (G.obj R) → cover p (G.obj R) :=
      fun x => ⟨fun i => x.val (i + 1), fun i => x.property (i + 1)⟩
    constructor
    · rintro ⟨_, k, rfl⟩
      change IsUnit (algebraMap ℤ (Module.End ℤ (cover p (G.obj R))) ((p : ℤ) ^ k))
      rw [map_pow]
      apply IsUnit.pow
      rw [Module.End.isUnit_iff]
      change Function.Bijective (fun x : cover p (G.obj R) => (p : ℤ) • x)
      simp only [natCast_zsmul]
      constructor
      · intro x y he
        apply Subtype.ext
        funext i
        exact (x.property i).symm.trans
          ((congrArg (fun z : cover p (G.obj R) => z.val (i + 1)) he).trans (y.property i))
      · intro x
        refine ⟨shift x, Subtype.ext ?_⟩
        funext i
        exact x.property i
    · intro y
      obtain ⟨k, hk⟩ := exhaust (y.val 0)
      have hy : (p : ℤ) ^ k • y ∈ tate p (G.obj R) := by
        change (p : ℤ) ^ k • y.val 0 = 0
        rw [← Nat.cast_pow, natCast_zsmul]
        exact kill k _ hk
      exact ⟨(⟨_, hy⟩, ⟨_, k, rfl⟩), rfl⟩
    · intro x y he
      exact ⟨1, congrArg (fun z => (1 : Submonoid.powers (p : ℤ)) • z)
        (Subtype.ext he : x = y)⟩
