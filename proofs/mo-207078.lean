import OMAStatements.S_mo_207078
import Mathlib

/-!
Let N = T - 1. Each Hodge piece V_p is T-stable, hence N-stable. The form x ↦ Q x (c x) is
T-invariant. If x ∈ V_p with N (N x) = 0, put y = N x: then T x = x + y and T (T x) = x + 2y, and
expanding the invariance for x and T x gives Q y (c y) = 0, so y = 0 by positivity. By induction on
the nilpotency index N vanishes on every V_p, hence on their sum, which is everything.
-/

open OMA.S_mo_207078 in
theorem OMA.solution : type_of% @OMA.S_mo_207078.main := by
  intro V _ _ _ w F c Q T hc hF hsup hpos hTF hcT hQT hnil
  set N : Module.End ℂ V := T.toLinearMap - 1 with hN
  have hNx : ∀ x, N x = T x - x := fun x => rfl
  have hmem : ∀ p x, x ∈ HodgePiece w F c p → T x ∈ HodgePiece w F c p := by
    intro p x hx
    simp only [HodgePiece, Submodule.mem_inf, Submodule.mem_comap] at hx ⊢
    exact ⟨hTF p x hx.1, by rw [hcT]; exact hTF _ _ hx.2⟩
  have hNmem : ∀ p x, x ∈ HodgePiece w F c p → N x ∈ HodgePiece w F c p := by
    intro p x hx
    rw [hNx]
    exact sub_mem (hmem p x hx) hx
  have hpowmem : ∀ p k x, x ∈ HodgePiece w F c p → (N ^ k) x ∈ HodgePiece w F c p := by
    intro p k
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih =>
      intro x hx
      rw [pow_succ', Module.End.mul_apply]
      exact hNmem p _ (ih x hx)
  have hinv : ∀ x, Q (T x) (c (T x)) = Q x (c x) := fun x => by rw [hcT, hQT]
  have key : ∀ p x, x ∈ HodgePiece w F c p → N (N x) = 0 → N x = 0 := by
    intro p x hx hNN
    by_contra hne
    have hy := hNmem p x hx
    have hTx : T x = x + N x := by rw [hNx]; abel
    have hTy : T (N x) = N x := by
      rw [hNx (N x)] at hNN
      exact sub_eq_zero.mp hNN
    have hTTx : T (T x) = x + N x + N x := by rw [hTx, map_add, hTy, hTx]
    have h1 := hinv x
    have h2 := hinv (T x)
    rw [hTx] at h1
    rw [hTTx, hTx] at h2
    simp only [map_add, LinearMap.add_apply] at h1 h2
    have hd : Q (N x) (c (N x)) = 0 := by
      linear_combination (1/2 : ℂ) * h2 - (1/2 : ℂ) * h1
    have := hpos p (N x) hy hne
    rw [hd, mul_zero, Complex.zero_re] at this
    exact lt_irrefl _ this
  have hzero : ∀ p x, x ∈ HodgePiece w F c p → N x = 0 := by
    intro p x hx
    obtain ⟨n, hn⟩ := hnil
    have hk : ∀ k, ∀ x ∈ HodgePiece w F c p, (N ^ (k+1)) x = 0 → N x = 0 := by
      intro k
      induction k with
      | zero => intro x _ h; simpa using h
      | succ k ih =>
        intro x hx h
        apply ih x hx
        have e1 : (N ^ (k+1)) x = N ((N ^ k) x) := by rw [pow_succ', Module.End.mul_apply]
        have e2 : (N ^ (k+1+1)) x = N (N ((N ^ k) x)) := by
          rw [pow_succ', Module.End.mul_apply, e1]
        rw [e1]
        exact key p _ (hpowmem p k x hx) (by rw [← e2]; exact h)
    apply hk n x hx
    rw [pow_succ, hn, zero_mul, LinearMap.zero_apply]
  have hall : ∀ x, N x = 0 := by
    intro x
    have hx : x ∈ ⨆ p, HodgePiece w F c p := by rw [hsup]; exact Submodule.mem_top
    exact Submodule.iSup_induction _ (motive := fun x => N x = 0) hx
      (fun p x hx => hzero p x hx) (map_zero N)
      (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
  ext x
  have := hall x
  rw [hNx, sub_eq_zero] at this
  rw [LinearEquiv.refl_apply]
  exact this
