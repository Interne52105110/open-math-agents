import OMAStatements.S_mo_421866
import Mathlib

/-!
Shift the compatible sequence to cancel any power of p.
Separate fixed vectors by the two summands and use scalar units on a rational plane.
-/

open OMA.S_mo_421866 in
theorem OMA.solution : type_of% @OMA.S_mo_421866.main := by
  have extz {p : ℕ} {A : Type} [AddCommGroup A] (x : TateModule p A)
      (h : ∀ n, x.seq n = 0) : x = tateZero p A := by
    cases x
    congr 1
    exact funext h
  have shift {p : ℕ} {A : Type} [AddCommGroup A] (x : TateModule p A) (n m : ℕ) :
      p ^ m • x.seq (n + m) = x.seq n := by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, mul_smul, Nat.add_succ, x.compat, ih]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p A _ x h
    apply extz
    intro n
    rw [← x.compat n]
    exact congrArg (fun y : TateModule p A => y.seq (n + 1)) h
  · intro G _ p A _ _
    rintro ⟨m, hm⟩
    have kill (x : TateModule p A) (hx : ∀ g : G, ∀ n, g • x.seq n = x.seq n) :
        ∀ n, x.seq n = 0 := by
      intro n
      rw [← shift x n m]
      exact hm _ (fun g => hx g _) ⟨_, x.torsion _⟩
    constructor
    · intro x hx
      exact extz x (kill x fun g n => congrArg (fun y : TateModule p A => y.seq n) (hx g))
    · rintro ⟨x, k⟩ h
      have fix (g : G) (n : ℕ) : g • x.seq n = x.seq n := by
        have eq := h g (n + k)
        change p ^ k • (g • x.seq (n + k)) = p ^ k • x.seq (n + k) at eq
        rwa [smul_comm, shift] at eq
      intro n
      change p ^ 0 • x.seq n = p ^ k • (0 : A)
      rw [kill x fix, smul_zero, smul_zero]
  · intro G _ p A _ _
    rintro ⟨x, hx, hg⟩
    refine ⟨(x, 0), ?_, ?_⟩
    · intro g n
      simp [hg]
    · intro h
      apply hx
      apply extz
      intro n
      have e := h n
      simpa [tateZero] using e
  · intro k G V _ _ _ _ _ _
    have sep (W : Submodule k V) (χ : G → kˣ) (hw : ActsByCharacter W χ)
        (hn : ∃ g, χ g ≠ 1) (v : V) (hv : v ∈ W) (hf : v ∈ GaloisFixed k G V) :
        v = 0 := by
      obtain ⟨g, hg⟩ := hn
      have h : ((χ g : k) - 1) • v = 0 := by
        rw [sub_smul, one_smul, ← hw g v hv, show g • v = v from hf g, sub_self]
      exact (smul_eq_zero.mp h).resolve_left (fun e => hg (Units.ext (sub_eq_zero.mp e)))
    refine ⟨?_, ?_, ?_⟩
    · intro g v hv
      rw [show g • v = v from hv g]
      exact hv
    · intro W χ hw hn
      exact eq_bot_iff.mpr fun v hv => (sep W χ hw hn v hv.1 hv.2)
    · intro U W χ ψ top dis hu hw hn hm
      apply eq_bot_iff.mpr
      intro v hv
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp
        (show v ∈ U ⊔ W by rw [top]; exact Submodule.mem_top)
      have fx : x ∈ GaloisFixed k G V := by
        intro g
        have e : g • (x + y) = x + y := hv g
        rw [smul_add] at e
        have h : g • x - x ∈ U ⊓ W := by
          constructor
          · rw [hu g x hx]
            exact U.sub_mem (U.smul_mem _ hx) hx
          · rw [show g • x - x = y - g • y from sub_eq_sub_iff_add_eq_add.mpr (e.trans (add_comm _ _)), hw g y hy]
            exact W.sub_mem hy (W.smul_mem _ hy)
        rw [dis] at h
        exact sub_eq_zero.mp (show g • x - x = 0 from h)
      rw [sep U χ hu hn x hx fx, zero_add] at hv ⊢
      exact (sep W ψ hw hm y hy hv)
  · let U := (⊤ : Submodule ℚ ℚ).prod (⊥ : Submodule ℚ ℚ)
    let W := (⊥ : Submodule ℚ ℚ).prod (⊤ : Submodule ℚ ℚ)
    refine ⟨ℚˣ, inferInstance, ℚ × ℚ, inferInstance, inferInstance, inferInstance,
      inferInstance, U, W, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun g _ h => U.smul_mem (g : ℚ) h
    · exact fun g _ h => W.smul_mem (g : ℚ) h
    · intro h
      have e : ((1, 0) : ℚ × ℚ) ∈ U := by simp [U]
      rw [h] at e
      simp at e
    · intro h
      have e : ((0, 1) : ℚ × ℚ) ∈ U := by rw [h]; exact Submodule.mem_top
      simp [U] at e
    · intro h
      have e : ((0, 1) : ℚ × ℚ) ∈ W := by simp [W]
      rw [h] at e
      simp at e
    · intro h
      have e : ((1, 0) : ℚ × ℚ) ∈ W := by rw [h]; exact Submodule.mem_top
      simp [W] at e
    · apply eq_top_iff.mpr
      rintro ⟨x, y⟩ _
      exact Submodule.mem_sup.mpr ⟨(x, 0), by simp [U], (0, y), by simp [W], by simp⟩
    · apply eq_bot_iff.mpr
      rintro ⟨x, y⟩ h
      exact Prod.ext (show x = 0 from h.2.1) (show y = 0 from h.1.2)
    · apply eq_bot_iff.mpr
      intro v hv
      have e : (2 : ℚ) • v = v := hv (Units.mk0 2 (by norm_num))
      rw [two_smul] at e
      exact show v = 0 from add_left_cancel (e.trans (add_zero v).symm)
