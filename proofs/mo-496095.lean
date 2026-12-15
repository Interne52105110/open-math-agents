import OMAStatements.S_mo_496095
import Mathlib

/-!
The complex pairing with the gradient reduces to the cube of the last coordinate.
Solve for the radial coefficient first, then estimate the tangential solution by
the lower Gram bound and the two-dimensional Cauchy inequality.
-/

open OMA.S_mo_496095 Complex in
theorem OMA.solution : type_of% @OMA.S_mo_496095.main := by
  intro n _ z hz hf
  let V := Fin (n + 1) → ℂ
  let w := z (Fin.last n)
  intro N M t A B x y
  have split (u : V) : normSqVec u =
      (∑ j : Fin n, ‖u j.castSucc‖ ^ 2) + ‖u (Fin.last n)‖ ^ 2 :=
    Fin.sum_univ_castSucc _
  have ht : t ≤ 1 := by
    rw [split] at hz
    unfold t
    exact (le_add_of_nonneg_left (show 0 ≤ ∑ j : Fin n, ‖z j.castSucc‖^2 by positivity)).trans hz.le
  have ht3 : t ^ 3 ≤ 1 := pow_le_one₀ (by unfold t; positivity) ht
  have ha : 32 / 9 ≤ A := by unfold A; nlinarith [sq_nonneg (9*t-2)]
  have hb : 23 / 9 ≤ B := by unfold B; linarith
  have diag (u : V) : rInner u u = normSqVec u := by
    unfold rInner normSqVec
    exact Finset.sum_congr rfl fun j _ => by
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have sym (u v : V) : rInner u v = rInner v u := by
    unfold rInner
    apply Finset.sum_congr rfl
    intro j _
    simp [Complex.mul_re, mul_comm]
  have nn : rInner N N = A := by
    rw [diag, split]
    rw [split] at hz
    simp [N, gradF, norm_pow, mul_pow, ← Finset.mul_sum]
    unfold A t
    linarith
  have mm : rInner M M = A := by
    rw [diag, ← nn, diag]
    simp [M, N, normSqVec]
  have nm : rInner N M = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    change (N j * starRingEnd ℂ (I * N j)).re = 0
    rw [map_mul, mul_left_comm, Complex.mul_conj]
    simp
  have pair : (∑ j, z j * starRingEnd ℂ (N j)) = w ^ 3 := by
    rw [Fin.sum_univ_castSucc]
    have each (j : Fin n) : z j.castSucc * starRingEnd ℂ (N j.castSucc) =
        2 * (z j.castSucc)^2 := by
      simp [N, gradF, map_ofNat]
      ring
    have last : z (Fin.last n) * starRingEnd ℂ (N (Fin.last n)) =
        3 * z (Fin.last n)^3 := by
      simp [N, gradF, map_ofNat]
      ring
    rw [Finset.sum_congr rfl (fun j _ => each j), ← Finset.mul_sum, last]
    unfold w
    linear_combination 2 * hf
  have hx : x = (w ^ 3).re := by
    unfold x
    rw [sym, ← pair, Complex.re_sum]
    rfl
  have hy : y = (w ^ 3).im := by
    unfold y
    rw [← pair, Complex.im_sum]
    apply Finset.sum_congr rfl
    intro j _
    change (I * N j * starRingEnd ℂ (z j)).re = _
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have squares (u : ℂ) : u.re^2 + u.im^2 = ‖u‖^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  have xy : x^2 + y^2 = t^3 := by
    rw [hx, hy, squares, norm_pow]
    unfold t w
    ring
  have det : A * (A - (x^2 + y^2)) = A * B := by
    unfold B
    rw [xy]
  refine ⟨ha, hb, nn, mm, nm, xy, det, ?_⟩
  intro v
  let r := normSqVec v
  let H := hessF z v
  have hr : 0 ≤ r := by unfold r normSqVec; positivity
  have hH : ‖H‖ ≤ 6*r := by
    have hw : ‖w‖ ≤ 1 := by change ‖w‖ ^ 2 ≤ 1 at ht; nlinarith
    unfold H hessF r
    rw [split]
    refine (norm_add_le _ _).trans ?_
    rw [mul_add]
    apply add_le_add
    · refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      simp only [norm_mul, norm_pow]
      gcongr
      norm_num
    · rw [norm_mul, norm_mul, norm_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      norm_num
      linarith [show ‖z (Fin.last n)‖ ≤ 1 from hw]
  let d := (A*r - x*H.re - y*H.im) / B
  let a := (d*x - H.re) / A
  let b := (d*y - H.im) / A
  have ea : a*A = d*x - H.re := div_mul_cancel₀ _ (by linarith)
  have eb : b*A = d*y - H.im := div_mul_cancel₀ _ (by linarith)
  have ed : d*B = A*r - x*H.re - y*H.im := div_mul_cancel₀ _ (by linarith)
  have er : a*x+b*y = d-r := by
    apply mul_right_cancel₀ (show A ≠ 0 by linarith)
    unfold B at ed
    linear_combination x*ea + y*eb + d*xy - ed
  let S : V := fun j => (a : ℂ)*(N j - (x : ℂ)*z j) + (b : ℂ)*(M j - (y : ℂ)*z j)
  let C : V := fun j => S j - (r : ℂ)*z j
  have lin (u : V) : rInner S u =
      a * rInner N u + b * rInner M u - (d-r) * rInner z u := by
    rw [← er]
    simp only [rInner, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [S, Complex.mul_re, Complex.mul_im]
    ring
  have rad (u : V) : rInner C u = rInner S u - r * rInner z u := by
    simp only [rInner, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp [C, sub_mul, mul_assoc]
  have zz : rInner z z = 1 := (diag z).trans hz
  have sz : rInner S z = 0 := by rw [lin, zz]; change a*x+b*y - _ = _; linarith
  have sn : rInner S N = r*x-H.re := by
    rw [lin, nn, sym M, nm, sym z]
    change a*A + b*0 - (d-r)*x = _
    linarith
  have sm : rInner S M = r*y-H.im := by
    rw [lin, nm, mm, sym z]
    change a*0 + b*A - (d-r)*y = _
    linarith
  have cz : rInner C z = -r := by rw [rad, sz, zz]; ring
  refine ⟨S, C, ⟨a, b, fun _ => rfl⟩, fun _ => rfl, sz, cz, ?_, ?_, ?_⟩
  · rw [rad, sn, sym z]
    change r*x-H.re-r*x = -H.re
    ring
  · rw [rad, sm, sym z]
    change r*y-H.im-r*y = -H.im
    ring
  let Q := normSqVec S
  have eq : Q = a*(r*x-H.re)+b*(r*y-H.im) := by
    unfold Q
    rw [← diag, lin, sym N S, sym M S, sym z S, sn, sm, sz]
    ring
  have lower : (23/9)*(a^2+b^2) ≤ Q := by
    have e : Q = A*(a^2+b^2) - (a*x+b*y)^2 := by
      rw [eq]
      linear_combination (a*x+b*y)*er - a*ea - b*eb
    rw [e]
    have low : 23/9 ≤ A-(x^2+y^2) := by rw [xy]; exact hb
    nlinarith only [mul_le_mul_of_nonneg_right low (show 0 ≤ a^2+b^2 by positivity),
      sq_nonneg (a*y-b*x)]
  have upper : (r*x-H.re)^2+(r*y-H.im)^2 ≤ 49*r^2 := by
    have h1 : H.re^2+H.im^2 ≤ 36*r^2 := by
      rw [squares]
      nlinarith [norm_nonneg H]
    have h2 := mul_le_mul_of_nonneg_left (xy.le.trans ht3) (sq_nonneg r)
    nlinarith only [h1, h2, sq_nonneg (6*r*x+H.re), sq_nonneg (6*r*y+H.im)]
  have bound : Q ≤ 441/23*r^2 := by
    have cs : Q^2 ≤ (a^2+b^2)*((r*x-H.re)^2+(r*y-H.im)^2) := by
      rw [eq]
      nlinarith only [sq_nonneg (a*(r*y-H.im)-b*(r*x-H.re))]
    have hq := cs.trans (mul_le_mul_of_nonneg_left upper (by positivity))
    by_contra! h
    nlinarith only [hq, mul_le_mul_of_nonneg_right lower (sq_nonneg r),
      mul_pos (show 0 < Q by linarith [sq_nonneg r]) (sub_pos.mpr h)]
  refine ⟨bound, ?_⟩
  rw [← diag, rad, sym S, rad, sym z C, cz, sym z S, sz, diag]
  change Q - r*0 - r*(-r) ≤ 464/23*r^2
  linarith
