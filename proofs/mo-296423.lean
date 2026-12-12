import OMAStatements.S_mo_296423
import Mathlib

/-!
Part 1: send the `i`-th basis vector of `⨁ S(-deg i)` to the `i`-th generator.
Part 2: index `S(N)^K` by pairs `(i, w)` with `w` a word of length `n i - N` in the degree-one
generators, and send it to `(∏ w) e_i`. By induction on the length, every element of
`S_{D + e}` with `D ≥ 0` is a combination of words of length `e` with coefficients in `S_D`;
this gives surjectivity in all degrees `≥ -N`, and hence after multiplying by a power of `x_j`.
Part 3: compose. Part 4: a preimage of `(0, 1)` (degree `-1`) is zero when `N ≤ 0`; when `N ≥ 1`
a preimage of `(1, 0)` is a combination of `x_j` times elements of degree `-1`, whose images
have first coordinate `0`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_296423.main := by
  intro S _ r G
  have MonoH : ∀ (e : ℕ) (w : Fin e → Fin (r + 1)), G.homog (e : ℤ) (∏ t, G.gen (w t)) := by
    intro e
    induction e with
    | zero =>
      intro w
      rw [Fin.prod_univ_zero, Nat.cast_zero]
      exact G.homog_one
    | succ e ih =>
      intro w
      rw [Fin.prod_univ_succ]
      have h := G.homog_mul (G.gen_deg (w 0)) (ih (fun t => w t.succ))
      rwa [show (1 : ℤ) + (e : ℤ) = ((e + 1 : ℕ) : ℤ) by push_cast; ring] at h
  have PowH : ∀ (E : ℕ) (j : Fin (r + 1)), G.homog (E : ℤ) (G.gen j ^ E) := by
    intro E j
    induction E with
    | zero =>
      rw [pow_zero, Nat.cast_zero]
      exact G.homog_one
    | succ E ih =>
      rw [pow_succ]
      have h := G.homog_mul ih (G.gen_deg j)
      rwa [show (E : ℤ) + 1 = ((E + 1 : ℕ) : ℤ) by push_cast; ring] at h
  have Lem : ∀ (e : ℕ) (D : ℤ), 0 ≤ D → ∀ y : S, G.homog (D + e) y →
      ∃ x : (Fin e → Fin (r + 1)) → S, (∀ w, G.homog D (x w)) ∧
        y = ∑ w, (∏ t, G.gen (w t)) * x w := by
    intro e
    induction e with
    | zero =>
      intro D _ y hy
      refine ⟨fun _ => y, fun _ => by simpa using hy, ?_⟩
      simp
    | succ e ih =>
      intro D hD y hy
      have hy' : G.homog ((((D + e).toNat : ℕ) : ℤ) + 1) y := by
        have h : (((D + e).toNat : ℕ) : ℤ) + 1 = D + ((e + 1 : ℕ) : ℤ) := by
          push_cast
          omega
        rw [h]
        exact hy
      obtain ⟨c, hc, hyc⟩ := G.gen_deg1 _ y hy'
      have hc' : ∀ j, G.homog (D + e) (c j) := fun j => by
        have h := hc j
        rwa [Int.toNat_of_nonneg (show (0 : ℤ) ≤ D + e by omega)] at h
      choose x hx hcx using fun j => ih D hD (c j) (hc' j)
      refine ⟨fun w => x (w 0) (Fin.tail w), fun w => hx _ _, ?_⟩
      rw [hyc]
      show ∑ j, c j * G.gen j
        = ∑ w : Fin (e + 1) → Fin (r + 1), (∏ t, G.gen (w t)) * x (w 0) (Fin.tail w)
      rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Fin (r + 1)) _
        (fun w : Fin (e + 1) → Fin (r + 1) => (∏ t, G.gen (w t)) * x (w 0) (Fin.tail w))
        (fun _ => rfl), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [hcx j, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun w _ => ?_)
      show (∏ t, G.gen (w t)) * x j w * G.gen j
        = (∏ t, G.gen ((Fin.cons j w : Fin (e + 1) → Fin (r + 1)) t))
          * x ((Fin.cons j w : Fin (e + 1) → Fin (r + 1)) 0)
            (Fin.tail (Fin.cons j w : Fin (e + 1) → Fin (r + 1)))
      rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.tail_cons]
      simp only [Fin.cons_succ]
      ring
  have part1 : ∀ M : OMA.S_mo_296423.GradedModule G, OMA.S_mo_296423.IsFinGen M →
      ∃ (k : ℕ) (n : Fin k → ℤ) (f : OMA.S_mo_296423.GradedHom
        (OMA.S_mo_296423.twistDirectSum G n) M), OMA.S_mo_296423.IsGradedSurj f := by
    intro M hM
    let _ : AddCommGroup M.carrier := M.addCommGroup
    obtain ⟨k, deg, gen, hgen, hspan⟩ := hM
    have hsmul_sum : ∀ (a : S) (g : Fin k → M.carrier),
        M.smul a (∑ i, g i) = ∑ i, M.smul a (g i) := by
      intro a g
      obtain ⟨φ, hφ⟩ : ∃ φ : M.carrier →+ M.carrier, ∀ m, φ m = M.smul a m :=
        ⟨AddMonoidHom.mk' (M.smul a) (fun x y => M.smul_add a x y), fun _ => rfl⟩
      rw [← hφ, map_sum]
      exact Finset.sum_congr rfl (fun i _ => hφ _)
    have homog_sum : ∀ (d : ℤ) (g : Fin k → M.carrier), (∀ i, M.homog d (g i)) →
        M.homog d (∑ i, g i) := fun d g hg =>
      Finset.sum_induction g (M.homog d) (fun _ _ ha hb => M.homog_add ha hb) (M.homog_zero d)
        (fun i _ => hg i)
    refine ⟨k, fun i => -deg i, ⟨fun x => ∑ i, M.smul (x i) (gen i), ?_, ?_, ?_⟩, ?_⟩
    · intro x y
      show ∑ i, M.smul (x i + y i) (gen i)
        = ∑ i, M.smul (x i) (gen i) + ∑ i, M.smul (y i) (gen i)
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun i _ => M.add_smul _ _ _)
    · intro a x
      show ∑ i, M.smul (a * x i) (gen i) = M.smul a (∑ i, M.smul (x i) (gen i))
      rw [hsmul_sum]
      exact Finset.sum_congr rfl (fun i _ => M.mul_smul _ _ _)
    · intro d x hx
      apply homog_sum
      intro i
      have hxi : G.homog (d + -deg i) (x i) := hx i
      have h := M.homog_smul hxi (hgen i)
      rwa [show d + -deg i + deg i = d by ring] at h
    · intro d m hm
      obtain ⟨c, hc, hmc⟩ := hspan d m hm
      refine ⟨c, fun i => ?_, hmc.symm⟩
      show G.homog (d + -deg i) (c i)
      rw [← sub_eq_add_neg]
      exact hc i
  have part2 : ∀ (k : ℕ) (n : Fin k → ℤ) (N : ℤ), (∀ i, N ≤ n i) →
      ∃ (K : ℕ) (g : OMA.S_mo_296423.GradedHom
        (OMA.S_mo_296423.twistDirectSum G (fun _ : Fin K => N))
        (OMA.S_mo_296423.twistDirectSum G n)),
        OMA.S_mo_296423.IsEventuallySurj g ∧ OMA.S_mo_296423.IsProjSurj g := by
    intro k n N hN
    obtain ⟨e, he⟩ : ∃ e : Fin k → ℕ, ∀ i, (e i : ℤ) = n i - N :=
      ⟨fun i => (n i - N).toNat, fun i => Int.toNat_of_nonneg (by linarith [hN i])⟩
    obtain ⟨K, ⟨eqv⟩⟩ : ∃ K : ℕ, Nonempty ((Σ i : Fin k, (Fin (e i) → Fin (r + 1))) ≃ Fin K) :=
      ⟨_, ⟨Fintype.equivFin _⟩⟩
    obtain ⟨g, hg⟩ : ∃ g : (Fin K → S) → (Fin k → S), ∀ x i,
        g x i = ∑ w : Fin (e i) → Fin (r + 1), (∏ t, G.gen (w t)) * x (eqv ⟨i, w⟩) :=
      ⟨fun x i => ∑ w : Fin (e i) → Fin (r + 1), (∏ t, G.gen (w t)) * x (eqv ⟨i, w⟩),
        fun _ _ => rfl⟩
    have hgadd : ∀ x y, g (x + y) = g x + g y := by
      intro x y
      funext i
      rw [Pi.add_apply, hg, hg, hg, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun w _ => by rw [Pi.add_apply, mul_add])
    have hgsmul : ∀ (a : S) x, g (fun t => a * x t) = fun i => a * g x i := by
      intro a x
      funext i
      show g (fun t => a * x t) i = a * g x i
      rw [hg, hg, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun w _ => by ring)
    have hhom : ∀ d x, (∀ t, G.homog (d + N) (x t)) → ∀ i, G.homog (d + n i) (g x i) := by
      intro d x hx i
      rw [hg]
      exact Finset.sum_induction _ (G.homog (d + n i)) (fun _ _ ha hb => G.homog_add ha hb)
        (G.homog_zero _) (fun w _ => by
          have h := G.homog_mul (MonoH (e i) w) (hx (eqv ⟨i, w⟩))
          rwa [show ((e i : ℕ) : ℤ) + (d + N) = d + n i by rw [he i]; ring] at h)
    have ES : ∀ d, -N ≤ d → ∀ m : Fin k → S, (∀ i, G.homog (d + n i) (m i)) →
        ∃ p : Fin K → S, (∀ t, G.homog (d + N) (p t)) ∧ g p = m := by
      intro d hd m hm
      choose xs hxs hmx using fun i => Lem (e i) (d + N) (by linarith) (m i) (by
        rw [he i, show d + N + (n i - N) = d + n i by ring]
        exact hm i)
      obtain ⟨xs', hxs'⟩ : ∃ xs' : (Σ i : Fin k, (Fin (e i) → Fin (r + 1))) → S,
          ∀ s, xs' s = xs s.1 s.2 := ⟨_, fun _ => rfl⟩
      refine ⟨fun t => xs' (eqv.symm t), fun t => by
        show G.homog (d + N) (xs' (eqv.symm t))
        rw [hxs']
        exact hxs _ _, ?_⟩
      funext i
      rw [hg, hmx i]
      exact Finset.sum_congr rfl (fun w _ => by simp only [Equiv.symm_apply_apply, hxs'])
    refine ⟨K, ⟨g, hgadd, hgsmul, fun {d} {x} hx => hhom d x hx⟩,
      ⟨-N, fun d hd m hm => ES d hd m hm⟩, ?_⟩
    intro j d m hm
    obtain ⟨E, hE⟩ : ∃ E : ℕ, -N ≤ d + E := ⟨(-N - d).toNat, by omega⟩
    have hm' : ∀ i, G.homog ((d + E) + n i) (G.gen j ^ E * m i) := by
      intro i
      have hmi : G.homog (d + n i) (m i) := hm i
      have h := G.homog_mul (PowH E j) hmi
      rwa [show (E : ℤ) + (d + n i) = d + E + n i by ring] at h
    obtain ⟨p, hp, hgp⟩ := ES (d + E) hE (fun i => G.gen j ^ E * m i) hm'
    exact ⟨E, p, hp, hgp⟩
  have part3 : ∀ M : OMA.S_mo_296423.GradedModule G, OMA.S_mo_296423.IsFinGen M →
      ∃ (N : ℤ) (K : ℕ) (h : OMA.S_mo_296423.GradedHom
        (OMA.S_mo_296423.twistDirectSum G (fun _ : Fin K => N)) M),
        OMA.S_mo_296423.IsEventuallySurj h ∧ OMA.S_mo_296423.IsProjSurj h := by
    intro M hM
    obtain ⟨k, n, f, hf⟩ := part1 M hM
    obtain ⟨K, g, ⟨d0, hgE⟩, hgP⟩ := part2 k n (-∑ i, |n i|) (fun i => by
      have h1 : |n i| ≤ ∑ j, |n j| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (n j)) (Finset.mem_univ i)
      have h2 := neg_abs_le (n i)
      linarith)
    refine ⟨-∑ i, |n i|, K, ⟨fun x => f.toFun (g.toFun x), fun x y => ?_, fun a x => ?_,
      fun hx => f.map_homog (g.map_homog hx)⟩, ⟨d0, ?_⟩, ?_⟩
    · exact (congrArg f.toFun (g.map_add x y)).trans (f.map_add _ _)
    · exact (congrArg f.toFun (g.map_smul a x)).trans (f.map_smul _ _)
    · intro d hd m hm
      obtain ⟨p, hp, hfp⟩ := hf d m hm
      obtain ⟨q, hq, hgq⟩ := hgE d hd p hp
      exact ⟨q, hq, (congrArg f.toFun hgq).trans hfp⟩
    · intro j d m hm
      obtain ⟨p, hp, hfp⟩ := hf d m hm
      obtain ⟨e, q, hq, hgq⟩ := hgP j d p hp
      exact ⟨e, q, hq, (congrArg f.toFun hgq).trans ((f.map_smul _ _).trans (congrArg _ hfp))⟩
  refine ⟨part1, part2, part3, ?_⟩
  intro hS N K f hsurj
  obtain ⟨F, hF⟩ : ∃ F : (Fin K → S) → (Fin 2 → S), ∀ x, F x = f.toFun x :=
    ⟨f.toFun, fun _ => rfl⟩
  have hFadd : ∀ x y, F (x + y) = F x + F y := fun x y => by
    rw [hF, hF, hF]
    exact f.map_add x y
  have hFsmul : ∀ (a : S) x, F (fun i => a * x i) = fun i => a * F x i := fun a x => by
    rw [hF, hF]
    exact f.map_smul a x
  have hFh : ∀ (d : ℤ) x, (∀ i, G.homog (d + N) (x i)) →
      ∀ i : Fin 2, G.homog (d + (if i.1 = 0 then (0 : ℤ) else 1)) (F x i) := fun d x hx => by
    rw [hF]
    exact f.map_homog (d := d) (x := x) hx
  have hF0 : F 0 = 0 := by
    have h := hFadd 0 0
    rw [add_zero] at h
    exact add_eq_left.mp h.symm
  rcases le_or_gt N 0 with hN | hN
  · obtain ⟨p, hp, hfp⟩ := hsurj (-1) (fun i : Fin 2 => if i.1 = 0 then (0 : S) else 1) (by
      intro i
      show G.homog (-1 + (if i.1 = 0 then (0 : ℤ) else 1)) (if i.1 = 0 then (0 : S) else 1)
      by_cases h : i.1 = 0
      · rw [if_pos h, if_pos h]
        exact G.homog_zero _
      · rw [if_neg h, if_neg h, show (-1 : ℤ) + 1 = 0 by norm_num]
        exact G.homog_one)
    have hp0 : (fun i => p i : Fin K → S) = 0 :=
      funext fun i => G.homog_neg_eq_zero (show (-1 : ℤ) + N < 0 by omega) (hp i)
    have h1 : F 0 = fun i : Fin 2 => if i.1 = 0 then (0 : S) else 1 := by
      rw [← hp0, hF]
      exact hfp
    rw [hF0] at h1
    have h2 : (0 : S) = 1 := congrFun h1 1
    exact hS h2.symm
  · obtain ⟨p, hp, hfp⟩ := hsurj 0 (fun i : Fin 2 => if i.1 = 0 then (1 : S) else 0) (by
      intro i
      show G.homog (0 + (if i.1 = 0 then (0 : ℤ) else 1)) (if i.1 = 0 then (1 : S) else 0)
      by_cases h : i.1 = 0
      · rw [if_pos h, if_pos h, add_zero]
        exact G.homog_one
      · rw [if_neg h, if_neg h]
        exact G.homog_zero _)
    obtain ⟨d, hd⟩ : ∃ d : ℕ, N = (d : ℤ) + 1 := ⟨(N - 1).toNat, by omega⟩
    have hpi : ∀ i, G.homog ((d : ℤ) + 1) (p i) := fun i => by
      have h : G.homog (0 + N) (p i) := hp i
      rwa [zero_add, hd] at h
    choose c hc hpc using fun i => G.gen_deg1 d (p i) (hpi i)
    have hpeq : (p : Fin K → S) = ∑ j, fun i => G.gen j * c i j := by
      funext i
      rw [Finset.sum_apply, hpc i]
      exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
    let Fh : (Fin K → S) →+ (Fin 2 → S) := AddMonoidHom.mk' F hFadd
    have hFp : F p = ∑ j, fun t => G.gen j * F (fun i => c i j) t := by
      rw [hpeq]
      show Fh (∑ j, fun i => G.gen j * c i j) = _
      rw [map_sum]
      exact Finset.sum_congr rfl (fun j _ => hFsmul (G.gen j) (fun i => c i j))
    have hq : ∀ j, F (fun i => c i j) 0 = 0 := fun j =>
      G.homog_neg_eq_zero (by decide) (hFh (-1) (fun i => c i j) (fun i => by
        rw [show (-1 : ℤ) + N = d by omega]
        exact hc i j) 0)
    have h0 : F p 0 = 1 := (congrFun (hF p) 0).trans (congrFun hfp 0)
    rw [hFp, Finset.sum_apply] at h0
    simp only [hq, mul_zero, Finset.sum_const_zero] at h0
    exact hS h0.symm
