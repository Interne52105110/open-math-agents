import OMAStatements.S_mo_176580
import Mathlib

/-!
Expand each likelihood factor by the binomial theorem and the product of sums into a sum over
allocations u. Each term is a constant times a monomial in x times a monomial in y, whose
integral against the product law is the product of the two Dirichlet moments (Fubini for a
product of functions). The monomials are integrable because their integrals are the positive
moments. Multiplying by x i (or y i) raises one exponent by one, and the moment identity
rise t (k+1) = rise t k * (t + k) gives the posterior mean factor. Z > 0 since all weights are
nonnegative and the weight of u = 0 (if p < 1) or u = c (if p = 1) is positive.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_176580.main := by
  intro n a b c p mu nu hn hab hp0 hp1 hmu hnu L Z
  have _ : IsProbabilityMeasure mu := hmu.1
  have _ : IsProbabilityMeasure nu := hnu.1
  have ha : ∀ i, 0 < a i := fun i => (hab i).1
  have hb : ∀ i, 0 < b i := fun i => (hab i).2
  have hrise_pos : ∀ (t : ℝ) (k : ℕ), 0 < t → 0 < OMA.S_mo_176580.rise t k :=
    fun t k ht => Finset.prod_pos fun j _ => add_pos_of_pos_of_nonneg ht (Nat.cast_nonneg _)
  have hrs : ∀ (t : ℝ) (k : ℕ), OMA.S_mo_176580.rise t (k + 1) =
      OMA.S_mo_176580.rise t k * (t + k) := fun t k => Finset.prod_range_succ _ _
  have hmom_pos : ∀ d : OMA.S_mo_176580.Vec n, (∀ i, 0 < d i) →
      ∀ u, 0 < OMA.S_mo_176580.mom n d u := by
    intro d hd u
    unfold OMA.S_mo_176580.mom
    exact div_pos (Finset.prod_pos fun i _ => hrise_pos _ _ (hd i))
      (hrise_pos _ _ (Finset.sum_pos (fun i _ => hd i) ⟨⟨0, hn⟩, Finset.mem_univ _⟩))
  have hIa : ∀ u : OMA.S_mo_176580.Count n,
      Integrable (fun x : OMA.S_mo_176580.Vec n => ∏ j, x j ^ u j) mu := by
    intro u
    by_contra h
    exact (hmom_pos a ha u).ne' (by rw [← hmu.2.2 u]; exact integral_undef h)
  have hIb : ∀ u : OMA.S_mo_176580.Count n,
      Integrable (fun x : OMA.S_mo_176580.Vec n => ∏ j, x j ^ u j) nu := by
    intro u
    by_contra h
    exact (hmom_pos b hb u).ne' (by rw [← hnu.2.2 u]; exact integral_undef h)
  have hmom_succ : ∀ (d : OMA.S_mo_176580.Vec n) (u : OMA.S_mo_176580.Count n) (i : Fin n),
      OMA.S_mo_176580.mom n d (Function.update u i (u i + 1)) =
        OMA.S_mo_176580.mom n d u * ((d i + (u i : ℝ)) / (Finset.univ.sum d + ∑ j, (u j : ℝ))) := by
    intro d u i
    unfold OMA.S_mo_176580.mom
    have herase : ∏ j ∈ Finset.univ.erase i,
        OMA.S_mo_176580.rise (d j) (Function.update u i (u i + 1) j) =
        ∏ j ∈ Finset.univ.erase i, OMA.S_mo_176580.rise (d j) (u j) :=
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hP : ∏ j, OMA.S_mo_176580.rise (d j) (Function.update u i (u i + 1) j) =
        (∏ j, OMA.S_mo_176580.rise (d j) (u j)) * (d i + (u i : ℝ)) := by
      rw [← Finset.mul_prod_erase Finset.univ
          (fun j => OMA.S_mo_176580.rise (d j) (Function.update u i (u i + 1) j))
          (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j => OMA.S_mo_176580.rise (d j) (u j))
          (Finset.mem_univ i), herase, Function.update_self, hrs]
      ring
    have hserase : ∑ j ∈ Finset.univ.erase i, Function.update u i (u i + 1) j =
        ∑ j ∈ Finset.univ.erase i, u j :=
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hS : ∑ j, Function.update u i (u i + 1) j = (∑ j, u j) + 1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun j => Function.update u i (u i + 1) j)
          (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ (fun j => u j) (Finset.mem_univ i), hserase,
        Function.update_self]
      ring
    rw [hP, hS, hrs, Nat.cast_sum, mul_div_mul_comm]
  have hM5 : ∀ (x : OMA.S_mo_176580.Vec n) (u : OMA.S_mo_176580.Count n) (i : Fin n),
      ∏ j, x j ^ Function.update u i (u i + 1) j = x i * ∏ j, x j ^ u j := by
    intro x u i
    have herase : ∏ j ∈ Finset.univ.erase i, x j ^ Function.update u i (u i + 1) j =
        ∏ j ∈ Finset.univ.erase i, x j ^ u j :=
      Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => x j ^ Function.update u i (u i + 1) j)
        (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => x j ^ u j) (Finset.mem_univ i), herase,
      Function.update_self, pow_succ]
    ring
  have hE : ∀ x y : OMA.S_mo_176580.Vec n, OMA.S_mo_176580.likelihood n c p x y =
      ∑ u : OMA.S_mo_176580.Allocation n c,
        (∏ i, ((c i).choose (u i).val : ℝ) * p ^ ((u i).val) * (1 - p) ^ (c i - (u i).val)) *
          ((∏ j, x j ^ OMA.S_mo_176580.first n c u j) *
            ∏ j, y j ^ OMA.S_mo_176580.second n c u j) := by
    intro x y
    unfold OMA.S_mo_176580.likelihood
    have h1 : ∀ i, (p * x i + (1 - p) * y i) ^ (c i) = ∑ k : Fin (c i + 1),
        ((c i).choose k : ℝ) * p ^ (k : ℕ) * (1 - p) ^ (c i - k) * x i ^ (k : ℕ) *
          y i ^ (c i - k) := by
      intro i
      rw [add_pow, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_pow, mul_pow]
      ring
    rw [Finset.prod_congr rfl fun i _ => h1 i, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [OMA.S_mo_176580.first, OMA.S_mo_176580.second]
    rw [← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hgen : ∀ (F G : OMA.S_mo_176580.Allocation n c → OMA.S_mo_176580.Count n)
      (w : OMA.S_mo_176580.Allocation n c → ℝ),
      ∫ xy, ∑ u, w u * ((∏ j, xy.1 j ^ F u j) * ∏ j, xy.2 j ^ G u j) ∂(mu.prod nu) =
        ∑ u, w u * (OMA.S_mo_176580.mom n a (F u) * OMA.S_mo_176580.mom n b (G u)) := by
    intro F G w
    rw [integral_finsetSum _ fun u _ => ((hIa (F u)).mul_prod (hIb (G u))).const_mul (w u)]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [integral_const_mul, integral_prod_mul (fun x : OMA.S_mo_176580.Vec n => ∏ j, x j ^ F u j)
      (fun y : OMA.S_mo_176580.Vec n => ∏ j, y j ^ G u j), hmu.2.2, hnu.2.2]
  have hZ : Z = OMA.S_mo_176580.zsum n a b c p := by
    show ∫ xy, OMA.S_mo_176580.likelihood n c p xy.1 xy.2 ∂(mu.prod nu) = _
    rw [show (fun xy : OMA.S_mo_176580.Vec n × OMA.S_mo_176580.Vec n =>
        OMA.S_mo_176580.likelihood n c p xy.1 xy.2) = fun xy => ∑ u : OMA.S_mo_176580.Allocation n c,
        (∏ i, ((c i).choose (u i).val : ℝ) * p ^ ((u i).val) * (1 - p) ^ (c i - (u i).val)) *
          ((∏ j, xy.1 j ^ OMA.S_mo_176580.first n c u j) *
            ∏ j, xy.2 j ^ OMA.S_mo_176580.second n c u j) from by
        funext xy; exact hE xy.1 xy.2,
      hgen (OMA.S_mo_176580.first n c) (OMA.S_mo_176580.second n c) _]
    unfold OMA.S_mo_176580.zsum OMA.S_mo_176580.weight
    exact Finset.sum_congr rfl fun u _ => by ring
  have hX : ∀ i, ∫ xy, xy.1 i * L xy ∂(mu.prod nu) =
      Finset.univ.sum (fun u : OMA.S_mo_176580.Allocation n c => OMA.S_mo_176580.weight n a b c p u *
        ((a i + ((u i).val : Real)) / (Finset.univ.sum a +
          (Finset.univ.sum (fun j : Fin n => (OMA.S_mo_176580.first n c u j : Real)))))) := by
    intro i
    show ∫ xy, xy.1 i * OMA.S_mo_176580.likelihood n c p xy.1 xy.2 ∂(mu.prod nu) = _
    rw [show (fun xy : OMA.S_mo_176580.Vec n × OMA.S_mo_176580.Vec n =>
        xy.1 i * OMA.S_mo_176580.likelihood n c p xy.1 xy.2) =
        fun xy => ∑ u : OMA.S_mo_176580.Allocation n c,
        (∏ i, ((c i).choose (u i).val : ℝ) * p ^ ((u i).val) * (1 - p) ^ (c i - (u i).val)) *
          ((∏ j, xy.1 j ^ Function.update (OMA.S_mo_176580.first n c u) i
              (OMA.S_mo_176580.first n c u i + 1) j) *
            ∏ j, xy.2 j ^ OMA.S_mo_176580.second n c u j) from by
        funext xy
        rw [hE, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by rw [hM5]; ring,
      hgen (fun u => Function.update (OMA.S_mo_176580.first n c u) i
        (OMA.S_mo_176580.first n c u i + 1)) (OMA.S_mo_176580.second n c) _]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hmom_succ]
    simp only [OMA.S_mo_176580.weight, OMA.S_mo_176580.first]
    ring
  have hY : ∀ i, ∫ xy, xy.2 i * L xy ∂(mu.prod nu) =
      Finset.univ.sum (fun u : OMA.S_mo_176580.Allocation n c => OMA.S_mo_176580.weight n a b c p u *
        ((b i + (OMA.S_mo_176580.second n c u i : Real)) / (Finset.univ.sum b +
          (Finset.univ.sum (fun j : Fin n => (OMA.S_mo_176580.second n c u j : Real)))))) := by
    intro i
    show ∫ xy, xy.2 i * OMA.S_mo_176580.likelihood n c p xy.1 xy.2 ∂(mu.prod nu) = _
    rw [show (fun xy : OMA.S_mo_176580.Vec n × OMA.S_mo_176580.Vec n =>
        xy.2 i * OMA.S_mo_176580.likelihood n c p xy.1 xy.2) =
        fun xy => ∑ u : OMA.S_mo_176580.Allocation n c,
        (∏ i, ((c i).choose (u i).val : ℝ) * p ^ ((u i).val) * (1 - p) ^ (c i - (u i).val)) *
          ((∏ j, xy.1 j ^ OMA.S_mo_176580.first n c u j) *
            ∏ j, xy.2 j ^ Function.update (OMA.S_mo_176580.second n c u) i
              (OMA.S_mo_176580.second n c u i + 1) j) from by
        funext xy
        rw [hE, Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => by rw [hM5]; ring,
      hgen (OMA.S_mo_176580.first n c) (fun u => Function.update (OMA.S_mo_176580.second n c u) i
        (OMA.S_mo_176580.second n c u i + 1)) _]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hmom_succ]
    simp only [OMA.S_mo_176580.weight]
    ring
  have hwnn : ∀ u, 0 ≤ OMA.S_mo_176580.weight n a b c p u := fun u =>
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _)) (pow_nonneg (by linarith) _))
      (hmom_pos a ha _).le) (hmom_pos b hb _).le
  have hw0 : ∃ u0, 0 < OMA.S_mo_176580.weight n a b c p u0 := by
    rcases lt_or_eq_of_le hp1 with h | h
    · refine ⟨fun i => 0, ?_⟩
      unfold OMA.S_mo_176580.weight
      refine mul_pos (mul_pos (Finset.prod_pos fun i _ => ?_) (hmom_pos a ha _)) (hmom_pos b hb _)
      rw [Fin.val_zero, pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
        one_mul]
      exact pow_pos (by linarith) _
    · refine ⟨fun i => Fin.last (c i), ?_⟩
      unfold OMA.S_mo_176580.weight
      refine mul_pos (mul_pos (Finset.prod_pos fun i _ => ?_) (hmom_pos a ha _)) (hmom_pos b hb _)
      rw [Fin.val_last, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, one_mul, h,
        one_pow]
      norm_num
  have hZpos : 0 < OMA.S_mo_176580.zsum n a b c p := by
    obtain ⟨u0, hu0⟩ := hw0
    unfold OMA.S_mo_176580.zsum
    exact lt_of_lt_of_le hu0 (Finset.single_le_sum (fun u _ => hwnn u) (Finset.mem_univ u0))
  refine ⟨by rw [hZ]; exact hZpos, hZ, fun i => ⟨by rw [hX i], by rw [hY i]⟩⟩
