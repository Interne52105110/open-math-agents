import OMAStatements.S_mo_500868
import Mathlib

/-!
Reindex the norm by conjugation and decompose group elements by coset.
Use evaluation for the limits. In a sufficiently long projection two coordinates
agree on every proposed generator and hence on the entire generated subgroup.
-/

open OMA.S_mo_500868 in
theorem OMA.solution : type_of% @OMA.S_mo_500868.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro G M _ _ _ _
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨g,x,rfl⟩
    change normHom (⊤ : Subgroup G) M (g • x * x⁻¹) = 1
    rw [map_mul, map_inv, mul_inv_eq_one]
    apply Subtype.ext
    change (∏ h : (⊤ : Subgroup G), h.val • (g • x)) = ∏ h : (⊤ : Subgroup G), h.val • x
    refine Finset.prod_bij' (fun h _ => ⟨h.val * g,trivial⟩)
      (fun h _ => ⟨h.val * g⁻¹,trivial⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _
      exact Subtype.ext (mul_inv_cancel_right _ _)
    · intro a _
      exact Subtype.ext (inv_mul_cancel_right _ _)
    · intro a _
      exact (mul_smul a.val g x).symm
  · intro G _ H hn _ M _ _
    let A := augSubgroup (G ⧸ H) (fixedSubgroup H M)
    let f := (QuotientGroup.mk' A).comp (normHom H M)
    have ker : augSubgroup G M ≤ f.ker := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨g,x,rfl⟩
      change ((normHom H M (g • x * x⁻¹) : fixedSubgroup H M) :
        fixedSubgroup H M ⧸ A) = 1
      rw [QuotientGroup.eq_one_iff, map_mul, map_inv]
      apply Subgroup.subset_closure
      refine ⟨(g : G ⧸ H), normHom H M x, congrArg (· * (normHom H M x)⁻¹) ?_⟩
      apply Subtype.ext
      let r := Quotient.out (g : G ⧸ H)
      have hr : (r : G ⧸ H) = (g : G ⧸ H) := Quotient.out_eq _
      have hrg : r⁻¹ * g ∈ H := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hr,
          inv_mul_cancel]
      have he : r • (normHom H M x).val = g • (normHom H M x).val := by
        have h := (normHom H M x).property _ hrg
        conv_lhs => rw [← h, ← mul_smul, mul_inv_cancel_left]
      change (∏ h : H, h.val • (g • x)) = r • (normHom H M x).val
      rw [he]
      change _ = MulDistribMulAction.toMonoidHom M g (∏ h : H, h.val • x)
      rw [map_prod]
      refine Finset.prod_bij' (fun h _ => ⟨g⁻¹ * h.val * g, by
          simpa using hn.conj_mem h.val h.property g⁻¹⟩)
        (fun h _ => ⟨g * h.val * g⁻¹, hn.conj_mem _ h.property g⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro h _
        apply Subtype.ext
        simp [mul_assoc]
      · intro h _
        apply Subtype.ext
        simp [mul_assoc]
      · intro h _
        change h.val • (g • x) = g • ((g⁻¹ * h.val * g) • x)
        simp only [← mul_smul, mul_assoc, mul_inv_cancel_left]
    exact ⟨QuotientGroup.lift _ f ker, fun _ => rfl⟩
  · intro G _ H _ _ _ _ M _ _ x
    let T := (⊤ : Subgroup (G ⧸ H))
    let U := (⊤ : Subgroup G)
    let r (q : T) := Quotient.out q.val
    have hr (q : T) : (r q : G ⧸ H) = q.val := Quotient.out_eq _
    change (fixedSubgroup H M).subtype (∏ q : T, q.val • normHom H M x) =
      ∏ g : U, g.val • x
    rw [map_prod]
    have eq (q : T) : (fixedSubgroup H M).subtype (q.val • normHom H M x) =
        ∏ h : H, (r q * h.val) • x := by
      change MulDistribMulAction.toMonoidHom M (r q) (∏ h : H, h.val • x) = _
      rw [map_prod]
      exact Finset.prod_congr rfl fun h _ => (mul_smul _ _ _).symm
    simp_rw [eq]
    rw [← Fintype.prod_prod_type']
    have proj (q : T) (h : H) : ((r q * h.val : G) : G ⧸ H) = q.val := by
      rw [QuotientGroup.mk_mul, hr, (QuotientGroup.eq_one_iff _).mpr h.property, mul_one]
    refine Finset.prod_bij (fun p _ => ⟨r p.1 * p.2.val, trivial⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · rintro ⟨q,h⟩ _ ⟨q',h'⟩ _ e
      have he : r q * h.val = r q' * h'.val := congrArg Subtype.val e
      have hh : q = q' := Subtype.ext (by rw [← proj q h, he, proj])
      subst q'
      exact congrArg (fun z : H => (q,z)) (Subtype.ext (mul_left_cancel he))
    · intro g _
      let q : T := ⟨(g.val : G ⧸ H),trivial⟩
      have hm : (r q)⁻¹ * g.val ∈ H := by
        rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, hr]
        exact inv_mul_cancel _
      exact ⟨(q,⟨_,hm⟩), Finset.mem_univ _, Subtype.ext (mul_inv_cancel_left _ _)⟩
  · intro I _ A _ τ U _ π compat o bot
    refine ⟨MonoidHom.mk' (fun x => π o (x.val o)) (fun x y => map_mul _ _ _),
      fun _ => rfl, ?_⟩
    intro inj x y e
    apply Subtype.ext
    funext j
    apply inj j
    rw [← compat (bot j), ← compat (bot j) (y.val j), x.property, y.property]
    exact e
  · intro I _ A _ τ ident comp t top
    exact ⟨{
      toFun := fun x => x.val t
      invFun := fun a => ⟨fun i => τ (top i) a, fun h => comp h _ _⟩
      left_inv := fun x => Subtype.ext (funext fun i => x.property (top i))
      right_inv := fun a => ident t _ a
      map_mul' := fun _ _ => rfl }⟩
  · intro p _
    let B := Multiplicative (ZMod p)
    have ext (n : ℕ) (v : towerGroup p n) :
        ∃ w : ℕ → B, ∀ i : Fin n, w i.val = v i :=
      ⟨fun j => if h : j < n then v ⟨j,h⟩ else 1, fun i => dif_pos i.isLt⟩
    refine ⟨?_, ?_, ?_⟩
    · intro n
      simp [towerGroup, Nat.card_eq_fintype_card, ZMod.card]
    · intro n m h v
      obtain ⟨w,hw⟩ := ext n v
      exact ⟨fun i => w i.val, funext hw⟩
    · intro S
      let L := invLimit ℕ (towerGroup p) (fun h => towerProj p h)
      let n := Fintype.card (↥S → B) + 1
      let π : L →* towerGroup p n := MonoidHom.mk' (fun x => x.val n) (fun _ _ => rfl)
      refine ⟨n,π,?_,?_⟩
      · intro v
        obtain ⟨w,hw⟩ := ext n v
        exact ⟨⟨fun _ i => w i.val, fun _ => rfl⟩, funext hw⟩
      · obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt
          (fun i : Fin n => fun s : ↥S => π s.val i) (by rw [Fintype.card_fin]; exact Nat.lt_succ_self _)
        let D : Subgroup L := {
          carrier := {x | π x i = π x j}
          one_mem' := by simp
          mul_mem' := by
            intro a b ha hb
            change π a i = π a j at ha
            change π b i = π b j at hb
            simp [ha,hb]
          inv_mem' := by
            intro a ha
            change π a i = π a j at ha
            simp [ha] }
        have sub : Subgroup.closure (S : Set L) ≤ D :=
          (Subgroup.closure_le _).mpr fun x hx => congrFun e ⟨x,hx⟩
        obtain ⟨b,hb⟩ := exists_ne (1 : B)
        let v : towerGroup p n := fun k => if i = k then b else 1
        intro h
        have hv : v ∈ Subgroup.map π (Subgroup.closure (S : Set L)) := by rw [h]; exact Subgroup.mem_top _
        obtain ⟨x,hx,he⟩ := hv
        have hh : π x i = π x j := sub hx
        rw [he] at hh
        exact hb (by simpa [v,ne] using hh)
