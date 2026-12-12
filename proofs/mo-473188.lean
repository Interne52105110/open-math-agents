import OMAStatements.S_mo_473188
import Mathlib

/-!
Degree support: for `n < 0` the class is already zero in `H^n(A)`, and a cochain map sends the
zero cocycle to zero; for `n > 0` the target `H^n(B)` vanishes.
Hattori-Stallings trace: the ring is packaged as a Mathlib `Ring`, finite sums become `Finset`
sums. Expanding with the dual bases, `Tr_N(f g) = Σ_j Σ_i φ_i(g y_j) ψ_j(f x_i)` and
`Tr_M(g f) = Σ_i Σ_j ψ_j(f x_i) φ_i(g y_j)`, which agree in `R/[R,R]` term by term.
Basis independence is the case `g = id`. For `M₂(ℤ)` the matrix trace is invariant under the
relation defining `HH_0`, and `Tr(id)` has trace `2 ≠ 0`. The single-degree complexes have zero
groups outside their degree, and the integer value of a cocycle in the nonzero degree is
invariant under the (zero) coboundaries.
-/

open OMA.S_mo_473188 in
theorem OMA.solution : type_of% @OMA.S_mo_473188.main := by
  have gen : ∀ R : RingStruct,
      (∀ (M N : LeftMod R) (BM : DualBasis R M) (BN : DualBasis R N)
        (f : ModHom R M N) (g : ModHom R N M),
        hsTrace R N BN (modHomComp R f g) = hsTrace R M BM (modHomComp R g f)) ∧
      (∀ (M : LeftMod R) (B : DualBasis R M) (f g : ModHom R M M),
        hsTrace R M B (modHomZero R M M) = hh0Zero R ∧
        hsTrace R M B (modHomAdd R f g) = hh0Add R (hsTrace R M B f) (hsTrace R M B g)) := by
    intro R
    let _ : Ring R.Carrier := @Ring.ofMinimalAxioms R.Carrier ⟨R.add⟩ ⟨R.mul⟩ ⟨R.neg⟩ ⟨R.zero⟩
      ⟨R.one⟩ R.add_assoc R.zero_add R.add_left_neg R.mul_assoc R.one_mul R.mul_one
      R.left_distrib R.right_distrib
    let acgM : ∀ M : LeftMod R, AddCommGroup M.Carrier := fun M =>
      { @AddGroup.ofLeftAxioms M.Carrier ⟨M.add⟩ ⟨M.neg⟩ ⟨M.zero⟩ M.add_assoc M.zero_add
          M.add_left_neg with add_comm := M.add_comm }
    have homZero : ∀ (M N : LeftMod R) (h : ModHom R M N), h.toFun M.zero = N.zero := by
      intro M N h
      let _ := acgM M
      let _ := acgM N
      exact map_zero (AddMonoidHom.mk' h.toFun h.map_add)
    have sumR : ∀ (n : ℕ) (v : Fin n → R.Carrier), ringFinSum R n v = ∑ i, v i := by
      intro n
      induction n with
      | zero => intro v; rw [Fin.sum_univ_zero]; rfl
      | succ n ih => intro v; rw [Fin.sum_univ_castSucc, ← ih]; rfl
    have homSum : ∀ (M N : LeftMod R) (h : ModHom R M N) (n : ℕ) (v : Fin n → M.Carrier),
        h.toFun (modFinSum R M n v) = modFinSum R N n (fun i => h.toFun (v i)) := by
      intro M N h n
      induction n with
      | zero => intro v; exact homZero M N h
      | succ n ih =>
        intro v
        change h.toFun (M.add (modFinSum R M n (fun i => v i.castSucc)) (v (Fin.last n))) =
          N.add (modFinSum R N n (fun i => h.toFun (v i.castSucc))) (h.toFun (v (Fin.last n)))
        rw [h.map_add, ih]
    have regSum : ∀ (n : ℕ) (w : Fin n → R.Carrier),
        modFinSum R (regLeftMod R) n w = ringFinSum R n w := by
      intro n
      induction n with
      | zero => intro w; rfl
      | succ n ih =>
        intro w
        change R.add (modFinSum R (regLeftMod R) n (fun i => w i.castSucc)) (w (Fin.last n)) =
          R.add (ringFinSum R n (fun i => w i.castSucc)) (w (Fin.last n))
        rw [ih]
    have sumCongr : ∀ {ι : Type} (s : Finset ι) (a b : ι → R.Carrier),
        (∀ k, HH0Rel R (a k) (b k)) → HH0Rel R (∑ k ∈ s, a k) (∑ k ∈ s, b k) := by
      intro ι s a b h
      classical
      induction s using Finset.induction_on with
      | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .refl _
      | @insert k s hk ih =>
        rw [Finset.sum_insert hk, Finset.sum_insert hk]
        exact .add_congr (h k) ih
    have expand : ∀ (M N : LeftMod R) (BM : DualBasis R M) (BN : DualBasis R N)
        (f : ModHom R M N) (g : ModHom R N M) (j : Fin BN.rank),
        (BN.coord j).toFun (f.toFun (g.toFun (BN.basis j))) =
          ∑ i, R.mul ((BM.coord i).toFun (g.toFun (BN.basis j)))
            ((BN.coord j).toFun (f.toFun (BM.basis i))) := by
      intro M N BM BN f g j
      conv_lhs => rw [← BM.recon (g.toFun (BN.basis j))]
      rw [homSum M N f, homSum N (regLeftMod R) (BN.coord j)]
      refine (regSum _ _).trans ((sumR _ _).trans (Finset.sum_congr rfl (fun i _ => ?_)))
      exact (congrArg (BN.coord j).toFun (f.map_smul _ _)).trans ((BN.coord j).map_smul _ _)
    refine ⟨?_, ?_⟩
    · intro M N BM BN f g
      unfold hsTrace hh0Mk
      apply Quot.sound
      change HH0Rel R
        (ringFinSum R BN.rank (fun j => (BN.coord j).toFun (f.toFun (g.toFun (BN.basis j)))))
        (ringFinSum R BM.rank (fun i => (BM.coord i).toFun (g.toFun (f.toFun (BM.basis i)))))
      have E1 : ringFinSum R BN.rank
          (fun j => (BN.coord j).toFun (f.toFun (g.toFun (BN.basis j)))) =
          ∑ j, ∑ i, R.mul ((BM.coord i).toFun (g.toFun (BN.basis j)))
            ((BN.coord j).toFun (f.toFun (BM.basis i))) :=
        (sumR _ _).trans (Finset.sum_congr rfl (fun j _ => expand M N BM BN f g j))
      have E2 : ringFinSum R BM.rank
          (fun i => (BM.coord i).toFun (g.toFun (f.toFun (BM.basis i)))) =
          ∑ i, ∑ j, R.mul ((BN.coord j).toFun (f.toFun (BM.basis i)))
            ((BM.coord i).toFun (g.toFun (BN.basis j))) :=
        (sumR _ _).trans (Finset.sum_congr rfl (fun i _ => expand N M BN BM g f i))
      rw [E1, E2, Finset.sum_comm]
      exact sumCongr _ _ _ (fun i => sumCongr _ _ _ (fun j => HH0Rel.comm _ _))
    · intro M B f g
      refine ⟨?_, ?_⟩
      · unfold hsTrace hh0Zero
        apply congrArg (hh0Mk R)
        exact (sumR _ _).trans
          (Finset.sum_eq_zero (fun i _ => homZero M (regLeftMod R) (B.coord i)))
      · change hh0Mk R (ringFinSum R B.rank (fun i => (B.coord i).toFun
            (M.add (f.toFun (B.basis i)) (g.toFun (B.basis i))))) =
          hh0Mk R (R.add (ringFinSum R B.rank (fun i => (B.coord i).toFun (f.toFun (B.basis i))))
            (ringFinSum R B.rank (fun i => (B.coord i).toFun (g.toFun (B.basis i)))))
        apply congrArg (hh0Mk R)
        have e : ∀ i, (B.coord i).toFun (M.add (f.toFun (B.basis i)) (g.toFun (B.basis i))) =
            @HAdd.hAdd R.Carrier R.Carrier R.Carrier _ ((B.coord i).toFun (f.toFun (B.basis i)))
              ((B.coord i).toFun (g.toFun (B.basis i))) := fun i => (B.coord i).map_add _ _
        refine (sumR _ _).trans ?_
        refine (Finset.sum_congr rfl (fun i _ => e i)).trans ?_
        refine Finset.sum_add_distrib.trans ?_
        exact (congrArg₂ R.add (sumR _ _) (sumR _ _)).symm
  have key : ∀ G : AbGroup, G = zeroAbGroup → ∀ a b : G.Carrier, a = b := by
    rintro G rfl a b
    rfl
  have van : ∀ k n : ℤ, n ≠ k → CohomVanishesAt (singleDegComplex k) n := by
    intro k n hn c
    induction c using Quot.ind with
    | mk x => ?_
    apply congrArg (Quot.mk _)
    apply Subtype.ext
    exact key _ (if_neg hn) _ _
  refine ⟨?_, fun R M B B' f g => ⟨((gen R).2 M B f g).1, ((gen R).2 M B f g).2,
    (gen R).1 M M B' B f (modHomId R M)⟩, fun R M N BM BN f g => (gen R).1 M N BM BN f g,
    ?_, ?_⟩
  · intro A B φ hA hB n hn c
    rcases lt_or_gt_of_ne hn with h | h
    · rw [hA n h c]
      apply congrArg (Quot.mk (CoboundaryRel B n))
      apply Subtype.ext
      exact (φ.f n).map_zero
    · exact hB n h _
  · refine ⟨⟨Mat2.mk 0 1 0 0, Mat2.mk 0 0 1 0, fun h => absurd (congrArg Mat2.a h) (by decide)⟩,
      ?_⟩
    have inv : ∀ x y : mat2Ring.Carrier, HH0Rel mat2Ring x y →
        Mat2.a x + Mat2.d x = Mat2.a y + Mat2.d y := by
      intro x y h
      induction h with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | @add_congr a1 a2 b1 b2 _ _ ih1 ih2 =>
        show (Mat2.a a1 + Mat2.a b1) + (Mat2.d a1 + Mat2.d b1) =
          (Mat2.a a2 + Mat2.a b2) + (Mat2.d a2 + Mat2.d b2)
        omega
      | comm a b =>
        show (Mat2.a a * Mat2.a b + Mat2.b a * Mat2.c b) + (Mat2.c a * Mat2.b b + Mat2.d a * Mat2.d b)
          = (Mat2.a b * Mat2.a a + Mat2.b b * Mat2.c a) + (Mat2.c b * Mat2.b a + Mat2.d b * Mat2.d a)
        ring
    intro h
    have := congrArg (Quot.lift (fun x : mat2Ring.Carrier => Mat2.a x + Mat2.d x) inv) h
    change (2 : ℤ) = 0 at this
    exact absurd this (by decide)
  · refine ⟨⟨fun n hn => van (-1) n (by omega), ?_⟩, ⟨fun n hn => van 1 n (by omega), ?_⟩⟩
    · let F : Cohom (singleDegComplex (-1)) (-1) → ℤ :=
        Quot.lift (fun x => @id ℤ x.1) (fun x y h => by
          obtain ⟨w, hw⟩ := h
          change (0 : ℤ) = @id ℤ x.1 + -@id ℤ y.1 at hw
          omega)
      refine ⟨Quot.mk _ ⟨(1 : ℤ), rfl⟩, fun h => ?_⟩
      have := congrArg F h
      exact absurd this (by decide)
    · let F : Cohom (singleDegComplex 1) 1 → ℤ :=
        Quot.lift (fun x => @id ℤ x.1) (fun x y h => by
          obtain ⟨w, hw⟩ := h
          change (0 : ℤ) = @id ℤ x.1 + -@id ℤ y.1 at hw
          omega)
      refine ⟨Quot.mk _ ⟨(1 : ℤ), rfl⟩, fun h => ?_⟩
      have := congrArg F h
      exact absurd this (by decide)
