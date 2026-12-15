import OMAStatements.S_mo_253180
import Mathlib

/-!
A uniquely represented product gives a linear lower bound on product-set growth
by the two Kemperman transforms. Thus a quadratic ambient group would force
small tripling. The triangles (x, xy, xyy) for x,y in the set contradict
triangle removal, since independence forbids any additional triangles.
-/

open Finset SimpleGraph SimpleGraph.TripartiteFromTriangles in
open scoped Pointwise in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253180.main) := by
  classical
  rintro ⟨C, hC⟩
  let D := 9 * (|C| + 1)
  have hd : 0 < D := by unfold D; positivity
  let ε := 1 / (3 * D)^2
  have he : 0 < ε := by unfold ε; positivity
  have hp := triangleRemovalBound_pos he
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / triangleRemovalBound ε)
  have mp : 0 < m := by exact_mod_cast (lt_trans (by positivity : (0 : ℝ) < 1 / triangleRemovalBound ε) hm)
  let k := 3 * m
  have hk : 3 ≤ k := by unfold k; omega
  obtain ⟨G, g, f, s, hs, hc⟩ := hC k (by omega)
  let S := univ.image s
  have sc : S.card = k := by simp [S, card_image_of_injective _ hs.1]
  have sm (i) : s i ∈ S := mem_image_of_mem _ (mem_univ i)
  have unique (i : Fin k) (p q : ℕ) (hl : 1 ≤ p + q) (hu : p + q ≤ k)
      {a b : G} (ha : a ∈ S ^ p) (hb : b ∈ S ^ q)
      (hab : a * b = s i ^ (p + q)) : a = s i ^ p := by
    obtain ⟨u, rfl⟩ := mem_pow.mp ha
    obtain ⟨v, rfl⟩ := mem_pow.mp hb
    have liftS (x : S) : ∃ j, s j = x.val := by
      obtain ⟨j, -, hj⟩ := mem_image.mp x.property
      exact ⟨j, hj⟩
    choose l hl' using liftS
    let w := Fin.append (l ∘ u) (l ∘ v)
    have hw : w = fun _ => i := by
      funext j
      by_contra hn
      apply hs.2 i _ hl hu w ⟨j, hn⟩
      rw [← hab, List.ofFn_add]
      simp [w, hl']
    have hv (j : Fin p) : (u j).val = s i := by
      rw [← hl']
      exact congrArg s (by simpa [w] using congrFun hw (Fin.castAdd q j))
    simp [hv]
  have growth (A B : Finset G) (ha : 1 ∈ A) (hb : 1 ∈ B)
      (hu : ∀ a ∈ A, ∀ b ∈ B, a * b = 1 → a = 1) :
      A.card + B.card ≤ (A * B).card + 1 := by
    let N := Fintype.card G
    let weight (U V : Finset G) := (U.card + V.card) * (N + 1) + U.card
    let T := univ.filter fun z : Finset G × Finset G =>
      1 ∈ z.1 ∧ 1 ∈ z.2 ∧ z.1 * z.2 ⊆ A * B ∧
      (∀ a ∈ z.1, ∀ b ∈ z.2, a * b = 1 → a = 1)
    have ht : (A,B) ∈ T := mem_filter.mpr ⟨mem_univ _, ha, hb, Subset.rfl, hu⟩
    obtain ⟨⟨U,V⟩, huv, hmax⟩ := exists_max_image T (fun z => weight z.1 z.2) ⟨_, ht⟩
    have best := hmax _ ht
    change weight A B ≤ weight U V at best
    have cmp (X Y P Q : Finset G) (h : weight X Y ≤ weight P Q) :
        X.card + Y.card ≤ P.card + Q.card := by
      by_contra! h'
      have hN : P.card ≤ N := card_le_univ _
      have hmul := Nat.mul_le_mul_right (N+1) (show P.card + Q.card + 1 ≤ X.card + Y.card by omega)
      unfold weight at h
      rw [Nat.add_mul, one_mul] at hmul
      omega
    apply (cmp _ _ _ _ best).trans
    obtain ⟨u,v,sub,un⟩ := (mem_filter.mp huv).2
    change 1 ∈ U at u
    change 1 ∈ V at v
    change U * V ⊆ A * B at sub
    by_cases h : U ∩ V ⊆ {1}
    · have h1 := card_le_card h
      rw [card_singleton] at h1
      have h2 : U ∪ V ⊆ A * B := by
        apply Subset.trans _ sub
        intro a ha'
        rcases mem_union.mp ha' with h' | h'
        · exact mem_mul.mpr ⟨a,h',1,v,mul_one _⟩
        · exact mem_mul.mpr ⟨1,u,a,h',one_mul _⟩
      have := card_union_add_card_inter U V
      have := card_le_card h2
      omega
    obtain ⟨x,hx,hne⟩ := not_subset.mp h
    obtain ⟨xu,xv⟩ := mem_inter.mp hx
    have xn := mt mem_singleton.mpr hne
    let R := U.image (fun a => a * x)
    let L := V.image (fun b => x * b)
    have rc : R.card = U.card := card_image_of_injective _ (mul_left_injective x)
    have lc : L.card = V.card := card_image_of_injective _ (mul_right_injective x)
    have rx : 1 ∉ R := by
      intro hr
      obtain ⟨a,ha',e⟩ := mem_image.mp hr
      rw [un a ha' x xv e, one_mul] at e
      exact xn e
    have lx : 1 ∉ L := by
      intro hr
      obtain ⟨b,hb',e⟩ := mem_image.mp hr
      exact xn (un x xu b hb' e)
    let P := U.filter fun a => a * x ∈ U
    let Q := V.filter fun b => x * b ∈ V
    have pc : P.card = (U ∩ R).card := by
      rw [← card_image_of_injective P (mul_left_injective x)]
      congr 1
      ext a
      constructor
      · intro h'
        obtain ⟨z,hz,rfl⟩ := mem_image.mp h'
        exact mem_inter.mpr ⟨(mem_filter.mp hz).2, mem_image.mpr ⟨_,(mem_filter.mp hz).1,rfl⟩⟩
      · intro h'
        obtain ⟨hz,hi⟩ := mem_inter.mp h'
        obtain ⟨z,hz',rfl⟩ := mem_image.mp hi
        exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hz',hz⟩,rfl⟩
    have qc : Q.card = (V ∩ L).card := by
      rw [← card_image_of_injective Q (mul_right_injective x)]
      congr 1
      ext b
      constructor
      · intro h'
        obtain ⟨z,hz,rfl⟩ := mem_image.mp h'
        exact mem_inter.mpr ⟨(mem_filter.mp hz).2, mem_image.mpr ⟨_,(mem_filter.mp hz).1,rfl⟩⟩
      · intro h'
        obtain ⟨hz,hi⟩ := mem_inter.mp h'
        obtain ⟨z,hz',rfl⟩ := mem_image.mp hi
        exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hz',hz⟩,rfl⟩
    have t1 : (U ∪ R,Q) ∈ T := by
      refine mem_filter.mpr ⟨mem_univ _, mem_union_left _ u,
        mem_filter.mpr ⟨v, by simpa using xv⟩, ?_, ?_⟩
      · apply Subset.trans _ sub
        intro z hz
        obtain ⟨a,ha',b,hb',rfl⟩ := mem_mul.mp hz
        obtain ⟨bv,bx⟩ := mem_filter.mp hb'
        rcases mem_union.mp ha' with h' | h'
        · exact mul_mem_mul h' bv
        obtain ⟨c,hc',rfl⟩ := mem_image.mp h'
        rw [mul_assoc]
        exact mul_mem_mul hc' bx
      · intro a ha' b hb' e
        obtain ⟨bv,bx⟩ := mem_filter.mp hb'
        rcases mem_union.mp ha' with h' | h'
        · exact un a h' b bv e
        obtain ⟨c,hc',rfl⟩ := mem_image.mp h'
        rw [mul_assoc] at e
        rw [un c hc' _ bx e, one_mul] at e
        exact (lx (mem_image.mpr ⟨b,bv,e⟩)).elim
    have t2 : (P,V ∪ L) ∈ T := by
      refine mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨u, by simpa using xu⟩,
        mem_union_left _ v, ?_, ?_⟩
      · apply Subset.trans _ sub
        intro z hz
        obtain ⟨a,ha',b,hb',rfl⟩ := mem_mul.mp hz
        obtain ⟨au,ax⟩ := mem_filter.mp ha'
        rcases mem_union.mp hb' with h' | h'
        · exact mul_mem_mul au h'
        obtain ⟨c,hc',rfl⟩ := mem_image.mp h'
        rw [← mul_assoc]
        exact mul_mem_mul ax hc'
      · intro a ha' b hb' e
        obtain ⟨au,ax⟩ := mem_filter.mp ha'
        rcases mem_union.mp hb' with h' | h'
        · exact un a au b h' e
        obtain ⟨c,hc',rfl⟩ := mem_image.mp h'
        rw [← mul_assoc] at e
        exact (rx (mem_image.mpr ⟨a,au,un _ ax c hc' e⟩)).elim
    have h1 := hmax _ t1
    change weight (U ∪ R) Q ≤ weight U V at h1
    have h2 := cmp P (V ∪ L) U V (hmax _ t2)
    have h3 := card_union_add_card_inter U R
    have h4 := card_union_add_card_inter V L
    have h5 : (U ∩ R).card < U.card :=
      card_lt_card ⟨inter_subset_left, fun e => rx (mem_inter.mp (e u)).2⟩
    have h6 := Nat.mul_le_mul_right (N+1)
      (show U.card + V.card ≤ (U ∪ R).card + Q.card by omega)
    unfold weight at h1
    omega
  let i : Fin k := ⟨0, by omega⟩
  have grow (n : ℕ) (hn : n ≤ m) : n * (S ^ 3).card + 1 ≤ (S ^ (3*n)).card + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : 3 * (n+1) = 3*n + 3 := by omega
      let a := s i ^ (3*n)
      let b := s i ^ 3
      let U := S ^ (3*n)
      let V := S ^ 3
      have ua : a ∈ U := pow_mem_pow (sm i)
      have vb : b ∈ V := pow_mem_pow (sm i)
      have hg := growth ({a⁻¹} * U) (V * {b⁻¹})
        (by simpa using mul_mem_mul (mem_singleton_self a⁻¹) ua)
        (by simpa using mul_mem_mul vb (mem_singleton_self b⁻¹)) (by
          intro x hx y hy hxy
          obtain ⟨z,hz,u,hu,rfl⟩ := mem_mul.mp hx
          obtain ⟨v,hv,w,hw,rfl⟩ := mem_mul.mp hy
          obtain rfl := mem_singleton.mp hz
          obtain rfl := mem_singleton.mp hw
          have huv : u * v = s i ^ (3*n+3) := by
            rw [pow_add]
            change u * v = a * b
            rw [mul_assoc, ← mul_assoc u] at hxy
            exact (mul_inv_eq_iff_eq_mul.mp ((inv_mul_eq_iff_eq_mul.mp hxy).trans (mul_one a))).trans rfl
          rw [unique i (3*n) 3 (by omega) (by unfold k; omega) hu hv huv]
          exact inv_mul_cancel a)
      rw [card_singleton_mul, card_mul_singleton, ← mul_assoc, card_mul_singleton,
        mul_assoc, card_singleton_mul] at hg
      rw [e, pow_add, Nat.succ_mul]
      change U.card + V.card ≤ (U * V).card + 1 at hg
      specialize ih (by omega)
      change n * V.card + 1 ≤ U.card + n at ih
      change n * V.card + V.card + 1 ≤ (U * V).card + (n+1)
      omega
  have h3 : ((S ^ 3).card : ℝ) ≤ D * k := by
    have h := (grow m le_rfl).trans (Nat.add_le_add_right (card_le_univ _) m)
    have h' : (m : ℝ) * (S ^ 3).card + 1 ≤ Fintype.card G + (m : ℝ) := by exact_mod_cast h
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < m by positivity)
    have hc' := hc.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _))
    unfold D k
    unfold k at hc'
    push_cast at hc' ⊢
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast mp
    nlinarith only [hm', h', hc', sq_nonneg ((m : ℝ)-1), mul_nonneg (abs_nonneg C) (sq_nonneg (m : ℝ))]
  let B := S * S
  let E := B * S
  have sqU (a b c : G) (ha : a ∈ S) (hb : b ∈ S) (hc' : c ∈ S)
      (e : a * b = c * c) : a = c := by
    obtain ⟨j,-,rfl⟩ := mem_image.mp hc'
    simpa only [pow_one] using unique j 1 1 (by decide) (by omega) (a := a) (b := b)
      (by simpa using ha) (by simpa using hb) (by simpa [sq] using e)
  let F : S × S → S × B × E := fun ⟨x,y⟩ =>
    (x, ⟨x.val * y.val, mul_mem_mul x.property y.property⟩,
      ⟨x.val * y.val * y.val, mul_mem_mul (mul_mem_mul x.property y.property) y.property⟩)
  let t := univ.image F
  have tc : t.card = k * k := by
    have inj : Function.Injective F := by
      rintro ⟨x,y⟩ ⟨z,w⟩ h
      obtain rfl : x = z := congrArg Prod.fst h
      have h' : x.val * y.val = x.val * w.val := congrArg (fun p => p.2.1.val) h
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel h'))
    simp [t,card_image_of_injective _ inj,sc]
  have mt (x : S) (y : B) (z : E) :
      (x,y,z) ∈ t → ∃ a ∈ S, y.val = x.val * a ∧ z.val = y.val * a := by
    intro ht
    obtain ⟨⟨u,v⟩,-,rfl'⟩ := mem_image.mp ht
    simp only [F, Prod.mk.injEq] at rfl'
    obtain ⟨rfl,rfl,rfl⟩ := rfl'
    exact ⟨v.val,v.property,rfl,rfl⟩
  have ed : ExplicitDisjoint t := by
    constructor
    · intro x y z w h h'
      obtain ⟨a,-,e,g'⟩ := mt _ _ _ h
      obtain ⟨b,-,d,f'⟩ := mt _ _ _ h'
      obtain rfl := mul_left_cancel (g'.symm.trans f')
      exact Subtype.ext (mul_right_cancel (e.symm.trans d))
    · intro x y z w h h'
      obtain ⟨a,ha,e,g'⟩ := mt _ _ _ h
      obtain ⟨b,hb,d,f'⟩ := mt _ _ _ h'
      rw [e,mul_assoc] at g'
      rw [d,mul_assoc] at f'
      obtain rfl := sqU a a b ha ha hb (mul_left_cancel (g'.symm.trans f'))
      exact Subtype.ext (e.trans d.symm)
    · intro x y z w h h'
      obtain ⟨a,-,e,g'⟩ := mt _ _ _ h
      obtain ⟨b,-,d,f'⟩ := mt _ _ _ h'
      obtain rfl := mul_left_cancel (e.symm.trans d)
      exact Subtype.ext (g'.trans f'.symm)
  have na : NoAccidental t := by
    constructor
    intro x u y v z w h h' h''
    obtain ⟨a,ha,_,g'⟩ := mt _ _ _ h
    obtain ⟨b,hb,d,f'⟩ := mt _ _ _ h'
    obtain ⟨c,hc',e,_⟩ := mt _ _ _ h''
    rw [e,mul_assoc] at g'
    rw [d,mul_assoc] at f'
    obtain rfl := sqU c a b hc' ha hb (mul_left_cancel (g'.symm.trans f'))
    exact Or.inr (Or.inl (Subtype.ext (e.trans d.symm)))
  let N := Fintype.card S + Fintype.card B + Fintype.card E
  have kn : k ≤ N := by simp only [N,Fintype.card_coe,sc]; omega
  have nd : (N : ℝ) ≤ 3 * D * k := by
    have sb : S.card ≤ B.card := by
      rw [← card_mul_singleton S (s i)]
      exact card_le_card (mul_subset_mul_left (singleton_subset_iff.mpr (sm i)))
    have be : B.card ≤ E.card := by
      rw [← card_mul_singleton B (s i)]
      exact card_le_card (mul_subset_mul_left (singleton_subset_iff.mpr (sm i)))
    have ee : S ^ 3 = E := by simp [E,B,pow_succ]
    rw [ee] at h3
    have h : N ≤ 3 * E.card := by simp only [N,Fintype.card_coe]; omega
    have hh : (N : ℝ) ≤ 3 * E.card := by exact_mod_cast h
    linarith
  have far : (graph t).FarFromTriangleFree ε := by
    apply SimpleGraph.TripartiteFromTriangles.farFromTriangleFree
    rw [tc]
    change ε * ((N ^ 2 : ℕ) : ℝ) ≤ _
    push_cast
    unfold ε
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    nlinarith only [pow_le_pow_left₀ (by positivity) nd 2]
  have bound := far.le_card_cliqueFinset
  rw [card_triangles,tc] at bound
  simp only [Fintype.card_sum, ← add_assoc, Nat.cast_mul] at bound
  change triangleRemovalBound ε * (N : ℝ)^3 ≤ (k : ℝ) * k at bound
  have mlt := (div_lt_iff₀ hp).mp hm
  have mk : (m : ℝ) ≤ k := by exact_mod_cast (show m ≤ k by unfold k; omega)
  have nk : (k : ℝ) ≤ N := by exact_mod_cast kn
  have kp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hlt : 1 < (k : ℝ) * triangleRemovalBound ε :=
    mlt.trans_le (mul_le_mul_of_nonneg_right mk hp.le)
  nlinarith only [bound, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ kp.le nk 3) hp.le,
    mul_lt_mul_of_pos_right hlt (pow_pos kp 2)]
