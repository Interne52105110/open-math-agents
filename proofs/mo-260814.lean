import OMAStatements.S_mo_260814
import Mathlib

/-!
Distinct eigenvalues force a fixed vector onto one coordinate axis.
Factor Witt scalars into powers of p and units, and apply exactness
to the identity endomorphism modulo five.
-/

open OMA.S_mo_260814 in
theorem OMA.solution : type_of% @OMA.S_mo_260814.main := by
  intro p _ k _ _ _ _ _
  have hn : (5:k) ≠ 0 := NeZero.ne _
  constructor
  · obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot k 5
    refine ⟨ζ,hζ,?_⟩
    rintro x ⟨hx,hs⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    change x i ≠ 0 at hi
    refine ⟨⟨i,mul_ne_zero hn (pow_ne_zero _ hi)⟩,?_⟩
    intro a ha hb
    have cop : a.Coprime 5 := by interval_cases a <;> decide
    have h := hζ.pow_of_coprime a cop
    constructor
    · convert hs using 1
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow,← pow_mul,Nat.mul_comm,pow_mul,h.pow_eq_one,one_pow,one_mul]
    · rintro ⟨c,hc⟩
      have e (j : Fin 5) (hj : x j ≠ 0) : (ζ^a)^j.val = c := mul_right_cancel₀ hj (hc j)
      have s : ∑ j, x j ^ 5 = x i ^ 5 := by
        apply Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
        intro j _ hji
        have z : x j = 0 := by
          by_contra hj
          exact hji (Fin.ext (h.pow_inj j.isLt i.isLt ((e j hj).trans (e i hi).symm)))
        simp [z]
      exact pow_ne_zero 5 hi (s.symm.trans hs)
  · intro U V _ _ _ _ _ pull tr C _ _ δ E _ red β ht hd hr he
    have kill (x : C) (h : (p : WittVector p k) • x = 0) : x = 0 := by
      obtain ⟨u,rfl⟩ := (hd x).mp h
      have e := ht u
      rw [Subsingleton.elim (pull u) 0,map_zero] at e
      have z := (smul_eq_zero.mp e.symm).resolve_left hn
      rw [z,map_zero]
    constructor
    · intro r hr' x hx
      obtain ⟨n,b,rfl⟩ := WittVector.exists_eq_pow_p_mul' r hr'
      rw [mul_comm,mul_smul] at hx
      have h : (p:WittVector p k)^n • x = 0 := by
        simpa [smul_smul] using congrArg (fun z : C => (↑b⁻¹ : WittVector p k) • z) hx
      clear hx hr'
      induction n with
      | zero => simpa using h
      | succ n ih =>
        rw [pow_succ',mul_smul] at h
        exact ih (kill _ h)
    · let f := AddMonoidHom.id (ZMod 5)
      refine ⟨β f,?_,(he _).mpr ⟨f,rfl⟩⟩
      intro hz
      obtain ⟨g,hg⟩ := (hr f).mp hz
      have zg : g = 0 := by
        ext t
        have h : (5:ℕ) • g t = 0 := by
          rw [← map_nsmul, show (5:ℕ) • t = 0 by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul],map_zero]
        rw [nsmul_eq_mul] at h
        exact (mul_eq_zero.mp h).resolve_left (by norm_num)
      rw [zg,map_zero] at hg
      have h : (0 : ZMod 5) = 1 := DFunLike.congr_fun hg (1 : ZMod 5)
      exact absurd h (by decide)
