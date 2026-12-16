import OMAStatements.S_mo_207744
import Mathlib

/-!
At each parameter take formal sequences with the desired fiber as
coefficients and let X act by the parameter plus a right shift.
The product is torsion-free, and specialization picks out the constant
term of just one factor. For the matrices use characteristic pencils.
-/

open OMA.S_mo_207744 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_207744.main := by
  classical
  constructor
  · intro k _
    constructor
    · rintro ⟨m,h⟩
      let x : nodeMaximalIdeal k := ⟨⟨(X,0),by simp [nodalSubring]⟩,by
        change eval 0 X = (0 : k)
        simp⟩
      let y : nodeMaximalIdeal k := ⟨⟨(0,X),by simp [nodalSubring]⟩,by
        change eval 0 0 = (0 : k)
        simp⟩
      obtain ⟨r,hr⟩ := h x
      obtain ⟨s,hs⟩ := h y
      have a : r.val.1 * m.val.val.1 = X :=
        congrArg (fun z : nodeMaximalIdeal k => z.val.val.1) hr
      have b : r.val.2 * m.val.val.2 = 0 :=
        congrArg (fun z : nodeMaximalIdeal k => z.val.val.2) hr
      have c : s.val.2 * m.val.val.2 = X :=
        congrArg (fun z : nodeMaximalIdeal k => z.val.val.2) hs
      have rb : r.val.2 = 0 := (mul_eq_zero.mp b).resolve_right (by
        intro he
        rw [he,mul_zero] at c
        exact X_ne_zero c.symm)
      have ra : r.val.1.eval 0 = r.val.2.eval 0 := r.property
      rw [rb,eval_zero] at ra
      have ma : m.val.val.1.eval 0 = 0 := m.property
      obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr (show IsRoot r.val.1 0 from ra)
      rw [map_zero,sub_zero] at hp
      rw [hp,mul_assoc] at a
      have he := mul_left_cancel₀ X_ne_zero (a.trans (mul_one X).symm)
      have he' := congrArg (eval 0) he
      simp [ma] at he'
    · have family (R : Type) [CommRing R] (ι : k →+* R)
          (F : k → Type) [∀ a, AddCommGroup (F a)] [∀ a, Module R (F a)] :
          ∃ (M : Type) (_ : AddCommGroup M) (_ : Module k[X] M) (_ : Module R M)
            (_ : SMulCommClass k[X] R M) (spec : ∀ a, M →ₗ[R] F a),
            Module.Flat k[X] M ∧ (∀ a, Function.Surjective (spec a)) ∧
            (∀ a v, spec a v = 0 ↔ ∃ w : M, (X-C a) • w = v) := by
        let prev (v : (∀ b : k, ℕ → F b)) (a : k) (i : ℕ) : F a := if i = 0 then 0 else v a (i-1)
        let T : Module.End R (∀ b : k, ℕ → F b) :=
          { toFun := fun v a i => ι a • v a i + prev v a i
            map_add' := by
              intro v w
              funext a i
              simp only [prev,Pi.add_apply,smul_add]
              split <;> abel
            map_smul' := by
              intro r v
              funext a i
              simp only [prev,Pi.smul_apply,RingHom.id_apply,smul_add]
              rw [smul_comm (ι a) r]
              split <;> simp }
        let act : k[X] →+* Module.End R (∀ b : k, ℕ → F b) :=
          (aeval (R := R) T).toRingHom.comp (mapRingHom ι)
        let _ : Module k[X] (∀ b : k, ℕ → F b) := Module.compHom (∀ b : k, ℕ → F b) act
        have ax (v : (∀ b : k, ℕ → F b)) (a : k) (i : ℕ) :
            ((X : k[X]) • v) a i = ι a • v a i + prev v a i := by
          change act X v a i = _
          have e : act X = T := by simp [act]
          rw [e]
          rfl
        have ac (c : k) (v : (∀ b : k, ℕ → F b)) (a : k) (i : ℕ) :
            (C c • v) a i = ι c • v a i := by
          change act (C c) v a i = _
          have e : act (C c) = algebraMap R (Module.End R (∀ b : k, ℕ → F b)) (ι c) := by simp [act]
          rw [e]
          rfl
        have lin (c : k) (v : (∀ b : k, ℕ → F b)) (a : k) (i : ℕ) :
            ((X-C c) • v) a i = ι (a-c) • v a i + prev v a i := by
          rw [sub_smul,Pi.sub_apply,Pi.sub_apply,ax,ac,map_sub,sub_smul]
          abel
        let spec (a : k) : (∀ b : k, ℕ → F b) →ₗ[R] F a :=
          { toFun := fun v => v a 0
            map_add' := by intros; rfl
            map_smul' := by intros; rfl }
        have comm : SMulCommClass k[X] R (∀ b : k, ℕ → F b) :=
          ⟨fun p r v => (act p).map_smul r v⟩
        refine ⟨(∀ b : k, ℕ → F b),inferInstance,inferInstance,inferInstance,comm,spec,?_,?_,?_⟩
        · have triangular (p : k[X]) (v : (∀ b : k, ℕ → F b)) (a : k) (i : ℕ)
              (hv : ∀ j < i, v a j = 0) :
              (p • v) a i = ι (p.eval a) • v a i := by
            induction p using Polynomial.induction_on generalizing i with
            | C c => rw [eval_C,ac]
            | add p q hp hq =>
              rw [add_smul,Pi.add_apply,Pi.add_apply,hp _ hv,hq _ hv,eval_add,map_add,add_smul]
            | monomial n c ih =>
              rw [pow_succ',mul_left_comm,mul_smul,ax,ih i hv]
              simp only [eval_mul,eval_X,map_mul,smul_smul]
              have z : prev ((C c * X^n) • v) a i = 0 := by
                unfold prev
                split
                · rfl
                · rw [ih (i-1) (fun j hj => hv j (by omega)),hv _ (by omega),smul_zero]
              rw [z,add_zero]
          have tf : Module.IsTorsionFree k[X] (∀ b : k, ℕ → F b) := by
            apply Module.IsTorsionFree.of_smul_eq_zero
            intro p v he
            by_cases hp : p = 0
            · exact Or.inl hp
            right
            funext a
            have aux (q : k[X]) (hq : q ≠ 0) (hz : (q • v) a = 0) : v a = 0 := by
              induction dg : q.natDegree using Nat.strong_induction_on generalizing q with
              | h d ih =>
                by_cases root : q.eval a = 0
                · obtain ⟨b,hb⟩ := dvd_iff_isRoot.mpr (show IsRoot q a from root)
                  rw [hb] at hq hz dg
                  have nb := right_ne_zero_of_mul hq
                  rw [natDegree_mul (X_sub_C_ne_zero a) nb,natDegree_X_sub_C] at dg
                  refine ih b.natDegree (by omega) b nb ?_ rfl
                  rw [mul_smul] at hz
                  funext i
                  have e := congrFun hz (i+1)
                  simpa [lin,prev] using e
                · funext i
                  induction i using Nat.strong_induction_on with
                  | h i ih =>
                    have e := congrFun hz i
                    rw [triangular q v a i (fun j hj => ih j hj)] at e
                    have f := congrArg (fun z : F a => ι ((q.eval a)⁻¹) • z) e
                    simpa [smul_smul,← map_mul,root] using f
            exact aux p hp (congrFun he a)
          infer_instance
        · intro a x
          refine ⟨fun b _ => if h : a = b then h ▸ x else 0,?_⟩
          simp [spec]
        · intro c v
          constructor
          · intro hv
            change v c 0 = 0 at hv
            let w (a : k) : ℕ → F a := Nat.rec (motive := fun _ => F a) (ι ((a-c)⁻¹) • v a 0)
              (fun i y => ι ((a-c)⁻¹) • (v a (i+1) - y))
            let z : (∀ b : k, ℕ → F b) := fun a i => if a = c then v a (i+1) else w a i
            refine ⟨z,?_⟩
            funext a i
            rw [lin]
            by_cases h : a = c
            · subst a
              cases i <;> simp [prev,z,hv]
            · have ne := sub_ne_zero.mpr h
              have cancel (x : F a) : ι (a-c) • ι ((a-c)⁻¹) • x = x := by
                rw [smul_smul,← map_mul,mul_inv_cancel₀ ne,map_one,one_smul]
              cases i with
              | zero =>
                simp only [z,if_neg h,prev,if_true,add_zero]
                exact cancel _
              | succ i =>
                simp only [z,if_neg h,prev,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
                change ι (a-c) • ι ((a-c)⁻¹) • (v a (i+1) - w a i) + w a i = _
                rw [cancel,sub_add_cancel]
          · rintro ⟨w,rfl⟩
            change ((X-C c) • w) c 0 = 0
            simp [lin,prev]
      let R := ↥(nodalSubring k)
      let ι : k →+* R :=
        { toFun := fun a => ⟨(C a,C a),rfl⟩
          map_one' := by apply Subtype.ext; change (C (1 : k),C (1 : k)) = (1,1); simp
          map_zero' := by apply Subtype.ext; change (C (0 : k),C (0 : k)) = (0,0); simp
          map_add' := by
            intro a b
            apply Subtype.ext
            change (C (a+b),C (a+b)) = (C a+C b,C a+C b)
            simp
          map_mul' := by
            intro a b
            apply Subtype.ext
            change (C (a*b),C (a*b)) = (C a*C b,C a*C b)
            simp }
      let I (a : k) : Ideal R := if a = 0 then nodeMaximalIdeal k else ⊤
      obtain ⟨M,ag,mp,mr,co,spec,flat,surj,ker⟩ := family R ι (fun a => ↥(I a))
      refine ⟨M,ag,mp,mr,co,fun a => ↥(I a),fun _ => inferInstance,fun _ => inferInstance,
        spec,flat,surj,ker,?_,?_⟩
      · change Nonempty (↥(I 0) ≃ₗ[R] ↥(nodeMaximalIdeal k))
        have aux (J : Ideal R) (h : J = nodeMaximalIdeal k) :
            Nonempty (↥J ≃ₗ[R] ↥(nodeMaximalIdeal k)) := by
          subst J
          exact ⟨LinearEquiv.refl R _⟩
        exact aux (I 0) (if_pos rfl)
      · intro c hc
        change Nonempty (R ≃ₗ[R] ↥(I c))
        have aux (J : Ideal R) (h : J = ⊤) : Nonempty (R ≃ₗ[R] ↥J) := by
          subst J
          exact ⟨(Submodule.topEquiv (R := R) (M := R)).symm⟩
        exact aux (I c) (if_neg hc)
  · intro k _ _ r A B
    let P (D : Matrix (Fin r) (Fin r) k) := (-D).charmatrix
    let S (D : Matrix (Fin r) (Fin r) k) := (-D).charpoly.roots.toFinset
    have start (D : Matrix (Fin r) (Fin r) k) : (P D).map (eval 0) = D := by
      ext i j
      by_cases e : i = j <;> simp [P,Matrix.charmatrix,Matrix.scalar_apply,e]
    have bound (D : Matrix (Fin r) (Fin r) k) : (S D).card ≤ r := by
      refine le_trans (Multiset.toFinset_card_le _) ?_
      simpa using card_roots' (-D).charpoly
    have good (D : Matrix (Fin r) (Fin r) k) (t : k) (h : t ∉ S D) :
        IsUnit ((P D).map (eval t)).det := by
      rw [isUnit_iff_ne_zero]
      intro he
      apply h
      unfold S
      rw [Multiset.mem_toFinset,mem_roots (Matrix.charpoly_monic _).ne_zero]
      change eval t (P D).det = 0
      rw [← coe_evalRingHom,RingHom.map_det]
      exact he
    have both (t : k) (h : t ∉ S A ∪ S B) :
        IsLocallyFreeGlueing ((P A).map (eval t)) ((P B).map (eval t)) :=
      ⟨good A t (fun ht => h (Finset.mem_union_left _ ht)),
       good B t (fun ht => h (Finset.mem_union_right _ ht))⟩
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (S A ∪ S B)
    refine ⟨P A,P B,S A ∪ S B,start A,start B,?_,both,t,both t ht⟩
    have := Finset.card_union_le (S A) (S B)
    have := bound A
    have := bound B
    omega
