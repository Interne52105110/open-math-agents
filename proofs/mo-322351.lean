import OMAStatements.S_mo_322351
import Mathlib

/-!
All parts are elementary group theory with explicit finite lists of coset representatives.
Commensurability is handled through general lemmas: monotonicity, transitivity and
restriction of finite index, images under homomorphisms, and reflection along a
homomorphism with finite kernel (choosing, for every kernel element, one representative of
the corresponding coset).  Compactness statements are proved by translating open covers with
the left multiplication maps, and the fibre-product statements by projecting open rectangles.
Definition 1 and Definition 2 are then compared through the fibre product.  The sharpness
part uses that the integers are infinite.
-/

set_option maxHeartbeats 1600000 in
open Classical in
open OMA.S_mo_322351 in
theorem OMA.solution : type_of% @OMA.S_mo_322351.main := by
  -- basic group algebra
  have lcan : ∀ (G : Grp) (c x y : G.Carrier), G.mul c x = G.mul c y → x = y := by
    intro G c x y h
    have hx : x = G.mul (G.inv c) (G.mul c x) := by
      rw [← G.mul_assoc, G.inv_mul, G.one_mul]
    rw [hx, h, ← G.mul_assoc, G.inv_mul, G.one_mul]
  have inv_inv' : ∀ (G : Grp) (a : G.Carrier), G.inv (G.inv a) = a := by
    intro G a
    apply lcan G (G.inv a)
    rw [G.mul_inv, G.inv_mul]
  have mul_inv_rev' : ∀ (G : Grp) (a b : G.Carrier),
      G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
    intro G a b
    apply lcan G (G.mul a b)
    rw [G.mul_inv, G.mul_assoc, ← G.mul_assoc b, G.mul_inv, G.one_mul, G.mul_inv]
  have inv_one' : ∀ (G : Grp), G.inv G.one = G.one := by
    intro G
    have h := G.mul_inv G.one
    rwa [G.one_mul] at h
  have I4 : ∀ (G : Grp) (s b' z b : G.Carrier), G.mul s (G.inv b') = G.mul z (G.inv b) →
      G.mul (G.inv s) z = G.mul (G.inv b') b := by
    intro G s b' z b h
    calc G.mul (G.inv s) z = G.mul (G.inv s) (G.mul (G.mul z (G.inv b)) b) := by
          rw [G.mul_assoc, G.inv_mul, G.mul_one]
      _ = G.mul (G.inv s) (G.mul (G.mul s (G.inv b')) b) := by rw [h]
      _ = G.mul (G.inv b') b := by
          rw [G.mul_assoc s, ← G.mul_assoc (G.inv s), G.inv_mul, G.one_mul]
  -- finite index lemmas
  have fiMono : ∀ (G : Grp) (A D D' : Subgrp G), FiniteIndex A D →
      (∀ x, D.mem x → D'.mem x) → FiniteIndex A D' := by
    intro G A D D' h hD
    obtain ⟨R, h1, h2⟩ := h
    refine ⟨R, h1, fun a ha => ?_⟩
    obtain ⟨r, hr, hm⟩ := h2 a ha
    exact ⟨r, hr, hD _ hm⟩
  have fiCongr : ∀ (G : Grp) (A B A' B' : Subgrp G), FiniteIndex A B →
      (∀ x, A.mem x ↔ A'.mem x) → (∀ x, B.mem x ↔ B'.mem x) → FiniteIndex A' B' := by
    intro G A B A' B' h hA hB
    obtain ⟨R, h1, h2⟩ := h
    refine ⟨R, fun r hr => (hA r).1 (h1 r hr), fun a ha => ?_⟩
    obtain ⟨r, hr, hm⟩ := h2 a ((hA a).2 ha)
    exact ⟨r, hr, (hB _).1 hm⟩
  have commCongr : ∀ (G : Grp) (A B A' B' : Subgrp G), Commensurable A B →
      (∀ x, A.mem x ↔ A'.mem x) → (∀ x, B.mem x ↔ B'.mem x) → Commensurable A' B' := by
    intro G A B A' B' h hA hB
    obtain ⟨h1, h2⟩ := h
    have hI : ∀ x, (subgrpInter A B).mem x ↔ (subgrpInter A' B').mem x := by
      intro x
      show A.mem x ∧ B.mem x ↔ A'.mem x ∧ B'.mem x
      rw [hA x, hB x]
    exact ⟨fiCongr G _ _ _ _ h1 hA hI, fiCongr G _ _ _ _ h2 hB hI⟩
  have fiTrans : ∀ (G : Grp) (A B C : Subgrp G), (∀ x, B.mem x → A.mem x) →
      FiniteIndex A B → FiniteIndex B C → FiniteIndex A C := by
    intro G A B C hBA hAB hBC
    obtain ⟨R, hR1, hR2⟩ := hAB
    obtain ⟨S, hS1, hS2⟩ := hBC
    refine ⟨R.flatMap (fun r => S.map (fun s => G.mul r s)), ?_, ?_⟩
    · intro x hx
      obtain ⟨r, hr, hx'⟩ := List.mem_flatMap.1 hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx'
      exact A.mul_mem (hR1 r hr) (hBA s (hS1 s hs))
    · intro a ha
      obtain ⟨r, hr, hra⟩ := hR2 a ha
      obtain ⟨s, hs, hsa⟩ := hS2 _ hra
      refine ⟨G.mul r s, List.mem_flatMap.2 ⟨r, hr, List.mem_map.2 ⟨s, hs, rfl⟩⟩, ?_⟩
      rw [mul_inv_rev' G r s, G.mul_assoc]
      exact hsa
  have fiRestrict : ∀ (G : Grp) (A B D A' D' : Subgrp G), FiniteIndex B D →
      (∀ x, A'.mem x ↔ A.mem x ∧ B.mem x) → (∀ x, D'.mem x ↔ A.mem x ∧ D.mem x) →
      FiniteIndex A' D' := by
    intro G A B D A' D' hBD hA' hD'
    obtain ⟨R, -, hR2⟩ := hBD
    have hc : ∀ r, ∃ s, A'.mem s ∧
        ((∃ s', A'.mem s' ∧ D.mem (G.mul (G.inv r) s')) → D.mem (G.mul (G.inv r) s)) := by
      intro r
      by_cases h : ∃ s', A'.mem s' ∧ D.mem (G.mul (G.inv r) s')
      · obtain ⟨s', h1, h2⟩ := h
        exact ⟨s', h1, fun _ => h2⟩
      · exact ⟨G.one, A'.one_mem, fun h' => absurd h' h⟩
    choose T hT1 hT2 using hc
    refine ⟨R.map T, ?_, ?_⟩
    · intro x hx
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
      exact hT1 r
    · intro a ha
      obtain ⟨r, hr, hra⟩ := hR2 a ((hA' a).1 ha).2
      have hT := hT2 r ⟨a, ha, hra⟩
      refine ⟨T r, List.mem_map.2 ⟨r, hr, rfl⟩, (hD' _).2
        ⟨A.mul_mem (A.inv_mem ((hA' _).1 (hT1 r)).1) ((hA' a).1 ha).1, ?_⟩⟩
      have e : G.mul (G.inv (T r)) a =
          G.mul (G.inv (G.mul (G.inv r) (T r))) (G.mul (G.inv r) a) := by
        rw [mul_inv_rev' G, inv_inv' G, G.mul_assoc, ← G.mul_assoc r, G.mul_inv, G.one_mul]
      rw [e]
      exact D.mul_mem (D.inv_mem hT) hra
  have imgMem : ∀ (G H : Grp) (π : GrpHom G H) (A : Subgrp G) (x : G.Carrier),
      A.mem x → (subgrpImage π A).mem (π.toFun x) :=
    fun _ _ _ _ x hx => ⟨x, hx, rfl⟩
  have fiImage : ∀ (G H : Grp) (π : GrpHom G H) (A D : Subgrp G) (E : Subgrp H),
      FiniteIndex A D → (∀ x, D.mem x → E.mem (π.toFun x)) →
      FiniteIndex (subgrpImage π A) E := by
    intro G H π A D E hAD hDE
    obtain ⟨R, hR1, hR2⟩ := hAD
    refine ⟨R.map π.toFun, ?_, ?_⟩
    · intro y hy
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
      exact imgMem G H π A r (hR1 r hr)
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := hy
      obtain ⟨r, hr, hra⟩ := hR2 a ha
      refine ⟨π.toFun r, List.mem_map.2 ⟨r, hr, rfl⟩, ?_⟩
      rw [← π.map_inv, ← π.map_mul]
      exact hDE _ hra
  have fiRefl : ∀ (G H : Grp) (π : GrpHom G H) (A B D : Subgrp G) (E : Subgrp H),
      IsFiniteSubgrp (kerHom π) → FiniteIndex (subgrpImage π A) E →
      (∀ y, E.mem y → (subgrpImage π B).mem y) → (∀ x, A.mem x → B.mem x → D.mem x) →
      FiniteIndex A D := by
    intro G H π A B D E hKf hAE hEB hABD
    obtain ⟨Ks, hK⟩ := hKf
    obtain ⟨R, hR1, hR2⟩ := hAE
    have hc1 : ∀ ρ, ∃ r, A.mem r ∧ ((subgrpImage π A).mem ρ → π.toFun r = ρ) := by
      intro ρ
      by_cases h : (subgrpImage π A).mem ρ
      · obtain ⟨r, hr, hrρ⟩ := h
        exact ⟨r, hr, fun _ => hrρ⟩
      · exact ⟨G.one, A.one_mem, fun h' => absurd h' h⟩
    choose Rf hRf1 hRf2 using hc1
    have hc2 : ∀ k, ∃ s, A.mem s ∧
        ((∃ s', A.mem s' ∧ ∃ b, B.mem b ∧ G.mul s' (G.inv b) = k) →
          ∃ b, B.mem b ∧ G.mul s (G.inv b) = k) := by
      intro k
      by_cases h : ∃ s', A.mem s' ∧ ∃ b, B.mem b ∧ G.mul s' (G.inv b) = k
      · obtain ⟨s', h1, h2⟩ := h
        exact ⟨s', h1, fun _ => h2⟩
      · exact ⟨G.one, A.one_mem, fun h' => absurd h' h⟩
    choose Sf hSf1 hSf2 using hc2
    refine ⟨(R.map Rf).flatMap (fun r => (Ks.map Sf).map (fun s => G.mul r s)), ?_, ?_⟩
    · intro x hx
      obtain ⟨r, hr, hx'⟩ := List.mem_flatMap.1 hx
      obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx'
      obtain ⟨ρ, -, rfl⟩ := List.mem_map.1 hr
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hs
      exact A.mul_mem (hRf1 ρ) (hSf1 k)
    · intro a ha
      obtain ⟨ρ, hρ, hρa⟩ := hR2 (π.toFun a) (imgMem G H π A a ha)
      have hr : π.toFun (Rf ρ) = ρ := hRf2 ρ (hR1 ρ hρ)
      have hzA : A.mem (G.mul (G.inv (Rf ρ)) a) := A.mul_mem (A.inv_mem (hRf1 ρ)) ha
      have hzE : E.mem (π.toFun (G.mul (G.inv (Rf ρ)) a)) := by
        rw [π.map_mul, π.map_inv, hr]
        exact hρa
      obtain ⟨b, hb, hbz⟩ := hEB _ hzE
      have hk : G.mul (G.mul (G.inv (Rf ρ)) a) (G.inv b) ∈ Ks := by
        apply (hK _).1
        show π.toFun (G.mul (G.mul (G.inv (Rf ρ)) a) (G.inv b)) = H.one
        rw [π.map_mul, π.map_inv, hbz, H.mul_inv]
      obtain ⟨b', hb', hsb⟩ :=
        hSf2 (G.mul (G.mul (G.inv (Rf ρ)) a) (G.inv b)) ⟨_, hzA, b, hb, rfl⟩
      refine ⟨G.mul (Rf ρ) (Sf (G.mul (G.mul (G.inv (Rf ρ)) a) (G.inv b))),
        List.mem_flatMap.2 ⟨Rf ρ, List.mem_map.2 ⟨ρ, hρ, rfl⟩,
          List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, hk, rfl⟩, rfl⟩⟩, ?_⟩
      rw [mul_inv_rev' G, G.mul_assoc]
      apply hABD
      · exact A.mul_mem (A.inv_mem (hSf1 _)) hzA
      · rw [I4 G _ _ _ _ hsb]
        exact B.mul_mem (B.inv_mem hb') hb
  -- Part 2 (commensurability and homomorphisms)
  have part2 : ∀ (G Q : Grp) (π : GrpHom G Q) (A B : Subgrp G),
      (Commensurable A B → Commensurable (subgrpImage π A) (subgrpImage π B)) ∧
      (IsFiniteSubgrp (kerHom π) →
        (Commensurable A B ↔ Commensurable (subgrpImage π A) (subgrpImage π B))) := by
    intro G Q π A B
    have fwd : Commensurable A B → Commensurable (subgrpImage π A) (subgrpImage π B) := by
      intro h
      obtain ⟨h1, h2⟩ := h
      have hD : ∀ x, (subgrpInter A B).mem x →
          (subgrpInter (subgrpImage π A) (subgrpImage π B)).mem (π.toFun x) := by
        intro x hx
        obtain ⟨hxA, hxB⟩ := hx
        exact ⟨imgMem G Q π A x hxA, imgMem G Q π B x hxB⟩
      exact ⟨fiImage G Q π A _ _ h1 hD, fiImage G Q π B _ _ h2 hD⟩
    refine ⟨fwd, fun hK => ⟨fwd, fun h => ?_⟩⟩
    obtain ⟨h1, h2⟩ := h
    refine ⟨fiRefl G Q π A B (subgrpInter A B) _ hK h1 ?_ ?_,
      fiRefl G Q π B A (subgrpInter A B) _ hK h2 ?_ ?_⟩
    · intro y hy
      obtain ⟨-, hyB⟩ := hy
      exact hyB
    · intro x hxA hxB
      exact ⟨hxA, hxB⟩
    · intro y hy
      obtain ⟨hyA, -⟩ := hy
      exact hyA
    · intro x hxB hxA
      exact ⟨hxA, hxB⟩
  -- Part 3 (compact kernels and composition)
  have part3 : ∀ (F G Q : TopGrp) (τ : ContGrpHom F G) (α : ContGrpHom G Q),
      Function.Surjective τ.hom.toFun →
      IsCompactSubgrp F (kerHom τ.hom) →
      IsFiniteSubgrp (kerHom α.hom) →
      IsCompactSubgrp F (kerHom (compContHom α τ).hom) := by
    intro F G Q τ α hsurj hcomp hKf
    obtain ⟨Ks, hK⟩ := hKf
    intro C hCopen hCcov
    have hs : ∀ q, ∃ t, τ.hom.toFun t = q := hsurj
    choose T hT using hs
    have hsub : ∀ q : G.grp.Carrier, ∃ sub : List (F.grp.Carrier → Prop),
        (∀ V, V ∈ sub → C (fun z => V (F.grp.mul (F.grp.inv (T q)) z))) ∧
        (α.hom.toFun q = Q.grp.one →
          ∀ y, (kerHom τ.hom).mem y → ∃ V, V ∈ sub ∧ V y) := by
      intro q
      by_cases hq : α.hom.toFun q = Q.grp.one
      · obtain ⟨sub, hs1, hs2⟩ := hcomp
          (fun V => F.isOpen V ∧ C (fun z => V (F.grp.mul (F.grp.inv (T q)) z)))
          (fun V hV => hV.1) (by
            intro y hy
            have hy' : τ.hom.toFun y = G.grp.one := hy
            obtain ⟨U, hU, hUy⟩ := hCcov (F.grp.mul (T q) y) (by
              show α.hom.toFun (τ.hom.toFun (F.grp.mul (T q) y)) = Q.grp.one
              rw [τ.hom.map_mul, hT q, hy', G.grp.mul_one]
              exact hq)
            refine ⟨fun y' => U (F.grp.mul (T q) y'),
              ⟨F.isOpen_leftMul (T q) U (hCopen U hU), ?_⟩, hUy⟩
            have e : (fun z => U (F.grp.mul (T q) (F.grp.mul (F.grp.inv (T q)) z))) = U := by
              funext z
              rw [← F.grp.mul_assoc, F.grp.mul_inv, F.grp.one_mul]
            show C (fun z => U (F.grp.mul (T q) (F.grp.mul (F.grp.inv (T q)) z)))
            rw [e]
            exact hU)
        exact ⟨sub, fun V hV => (hs1 V hV).2, fun _ y hy => hs2 y hy⟩
      · exact ⟨[], fun V hV => by simp at hV, fun h => absurd h hq⟩
    choose S hS1 hS2 using hsub
    refine ⟨Ks.flatMap (fun q => (S q).map (fun V z => V (F.grp.mul (F.grp.inv (T q)) z))),
      ?_, ?_⟩
    · intro U hU
      obtain ⟨q, -, hU'⟩ := List.mem_flatMap.1 hU
      obtain ⟨V, hV, rfl⟩ := List.mem_map.1 hU'
      exact hS1 q V hV
    · intro x hx
      have hx' : α.hom.toFun (τ.hom.toFun x) = Q.grp.one := hx
      have hq : τ.hom.toFun x ∈ Ks := (hK _).1 hx'
      obtain ⟨V, hV, hVy⟩ := hS2 (τ.hom.toFun x) hx'
        (F.grp.mul (F.grp.inv (T (τ.hom.toFun x))) x) (by
          show τ.hom.toFun (F.grp.mul (F.grp.inv (T (τ.hom.toFun x))) x) = G.grp.one
          rw [τ.hom.map_mul, τ.hom.map_inv, hT, G.grp.inv_mul])
      exact ⟨_, List.mem_flatMap.2 ⟨_, hq, List.mem_map.2 ⟨V, hV, rfl⟩⟩, hVy⟩
  -- Part 4 (fibre products)
  have part4 : ∀ (F G Q : TopGrp) (ψ : ContGrpHom F Q) (α : ContGrpHom G Q),
      IsCompactSubgrp F (kerHom ψ.hom) →
      IsFiniteSubgrp (kerHom α.hom) →
      IsFiniteSubgrp (kerHom (fiberProdProj1 ψ α).hom) ∧
      IsCompactSubgrp (fiberProdTopGrp ψ α) (kerHom (fiberProdProj2 ψ α).hom) ∧
      (Function.Surjective ψ.hom.toFun →
        Function.Surjective (fiberProdProj2 ψ α).hom.toFun) := by
    intro F G Q ψ α hcomp hKf
    obtain ⟨Ks, hK⟩ := hKf
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨Ks.filterMap (fun g => if h : ψ.hom.toFun F.grp.one = α.hom.toFun g then
        some (⟨F.grp.one, g, h⟩ : FiberElem ψ.hom α.hom) else none),
        fun (x : FiberElem ψ.hom α.hom) => ⟨fun hx => ?_, fun hx => ?_⟩⟩
      · obtain ⟨xf, xs, xc⟩ := x
        have hx' : xf = F.grp.one := hx
        subst hx'
        have hg : xs ∈ Ks := by
          apply (hK _).1
          show α.hom.toFun xs = Q.grp.one
          rw [← xc, ψ.hom.map_one]
        refine List.mem_filterMap.2 ⟨xs, hg, ?_⟩
        rw [dif_pos xc]
      · obtain ⟨g, -, hg⟩ := List.mem_filterMap.1 hx
        show FiberElem.fst x = F.grp.one
        by_cases hc : ψ.hom.toFun F.grp.one = α.hom.toFun g
        · rw [dif_pos hc] at hg
          obtain rfl := Option.some.inj hg
          rfl
        · rw [dif_neg hc] at hg
          cases hg
    · intro C hCopen hCcov
      let Pc : (F.grp.Carrier → Prop) → Prop := fun U => F.isOpen U ∧
        ∃ W, C W ∧ ∃ V : G.grp.Carrier → Prop, G.isOpen V ∧ V G.grp.one ∧
          ∀ y : FiberElem ψ.hom α.hom, U (FiberElem.fst y) → V (FiberElem.snd y) → W y
      have hW : ∀ U, ∃ W : (fiberProdTopGrp ψ α).grp.Carrier → Prop, Pc U →
          (C W ∧ ∃ V : G.grp.Carrier → Prop, V G.grp.one ∧
            ∀ y : FiberElem ψ.hom α.hom, U (FiberElem.fst y) → V (FiberElem.snd y) → W y) := by
        intro U
        by_cases h : Pc U
        · obtain ⟨-, W', hW', V, -, hV1, hV2⟩ := h
          exact ⟨W', fun _ => ⟨hW', V, hV1, hV2⟩⟩
        · exact ⟨fun _ => True, fun h' => absurd h' h⟩
      choose Wf hWf using hW
      have cov : ∀ f, (kerHom ψ.hom).mem f → ∃ U, Pc U ∧ U f := by
        intro f hf
        have hf' : ψ.hom.toFun f = α.hom.toFun G.grp.one := by
          rw [α.hom.map_one]
          exact hf
        obtain ⟨W, hW, hWx⟩ := hCcov ⟨f, G.grp.one, hf'⟩ rfl
        obtain ⟨U, V, hU, hV, hUf, hV1, hsub⟩ := hCopen W hW ⟨f, G.grp.one, hf'⟩ hWx
        exact ⟨U, ⟨hU, W, hW, V, hV, hV1, hsub⟩, hUf⟩
      obtain ⟨sub, hs1, hs2⟩ := hcomp Pc (fun U hU => by
        obtain ⟨h, -⟩ := hU
        exact h) cov
      refine ⟨sub.map Wf, ?_, ?_⟩
      · intro W hW
        obtain ⟨U, hU, rfl⟩ := List.mem_map.1 hW
        exact (hWf U (hs1 U hU)).1
      · intro x hx
        have hx' : FiberElem.snd x = G.grp.one := hx
        have hf : (kerHom ψ.hom).mem (FiberElem.fst x) := by
          show ψ.hom.toFun (FiberElem.fst x) = Q.grp.one
          rw [FiberElem.compat x, hx', α.hom.map_one]
        obtain ⟨U, hU, hUx⟩ := hs2 _ hf
        obtain ⟨-, V, hV1, hV2⟩ := hWf U (hs1 U hU)
        exact ⟨Wf U, List.mem_map.2 ⟨U, hU, rfl⟩, hV2 x hUx (by rw [hx']; exact hV1)⟩
    · intro hψ g
      obtain ⟨f, hf⟩ := hψ (α.hom.toFun g)
      exact ⟨⟨f, g, hf⟩, rfl⟩
  refine ⟨fun G => ⟨?_, ?_, ?_⟩, part2, ?_, part4, ?_, ?_⟩
  -- Part 1 (equivalence relation)
  · intro A
    have h : FiniteIndex A (subgrpInter A A) := by
      refine ⟨[G.one], fun r hr => ?_, fun a ha => ⟨G.one, List.mem_singleton.2 rfl, ?_⟩⟩
      · rw [List.mem_singleton.1 hr]
        exact A.one_mem
      · rw [inv_one' G, G.one_mul]
        exact ⟨ha, ha⟩
    exact ⟨h, h⟩
  · intro A B h
    obtain ⟨h1, h2⟩ := h
    have hI : ∀ x, (subgrpInter A B).mem x ↔ (subgrpInter B A).mem x := fun _ => And.comm
    exact ⟨fiCongr G _ _ _ _ h2 (fun _ => Iff.rfl) hI, fiCongr G _ _ _ _ h1 (fun _ => Iff.rfl) hI⟩
  · intro A B C hAB hBC
    obtain ⟨h1, h2⟩ := hAB
    obtain ⟨h3, h4⟩ := hBC
    have k1 : FiniteIndex A (subgrpInter A (subgrpInter B C)) :=
      fiTrans G A (subgrpInter A B) _ (fun x hx => by
        obtain ⟨hxA, -⟩ := hx
        exact hxA) h1
        (fiRestrict G A B (subgrpInter B C) _ _ h3 (fun _ => Iff.rfl) (fun _ => Iff.rfl))
    have k2 : FiniteIndex C (subgrpInter C (subgrpInter A B)) :=
      fiTrans G C (subgrpInter B C) _ (fun x hx => by
        obtain ⟨-, hxC⟩ := hx
        exact hxC) h4
        (fiRestrict G C B (subgrpInter A B) _ _ h2 (fun _ => And.comm) (fun _ => Iff.rfl))
    refine ⟨fiMono G _ _ _ k1 ?_, fiMono G _ _ _ k2 ?_⟩
    · intro x hx
      obtain ⟨hxA, -, hxC⟩ := hx
      exact ⟨hxA, hxC⟩
    · intro x hx
      obtain ⟨hxC, hxA, -⟩ := hx
      exact ⟨hxA, hxC⟩
  -- Part 3
  · exact part3
  -- Part 5 (the two definitions)
  · intro C G Q α Γ hC hαs hαK
    constructor
    · rintro ⟨M, τ, hM, hτs, hτK, hcomm⟩
      refine ⟨M, compContHom α τ, hM, ?_, part3 M.grp G Q τ α hτs hτK hαK, ?_⟩
      · intro q
        obtain ⟨g, rfl⟩ := hαs q
        obtain ⟨m, rfl⟩ := hτs g
        exact ⟨m, rfl⟩
      · refine commCongr _ _ _ _ _ ((part2 G.grp Q.grp α.hom _ Γ).1 hcomm) (fun y => ?_)
          (fun _ => Iff.rfl)
        constructor
        · intro hy
          obtain ⟨g, hg, hgy⟩ := hy
          obtain ⟨m, hm, hmg⟩ := hg
          exact ⟨m, hm, (congrArg α.hom.toFun hmg).trans hgy⟩
        · intro hy
          obtain ⟨m, hm, hmy⟩ := hy
          exact ⟨τ.hom.toFun m, imgMem _ _ τ.hom M.arith m hm, hmy⟩
    · rintro ⟨M, τ, hM, hτs, hτK, hcomm⟩
      refine ⟨⟨fiberProdTopGrp τ α, subgrpPreimage (fiberProdProj1 τ α).hom M.arith⟩,
        fiberProdProj2 τ α, hC M G Q τ α hM hτs hαs hαK,
        (part4 M.grp G Q τ α hτK hαK).2.2 hτs, (part4 M.grp G Q τ α hτK hαK).2.1, ?_⟩
      apply ((part2 G.grp Q.grp α.hom _ Γ).2 hαK).2
      refine commCongr _ _ _ _ _ hcomm (fun y => ?_) (fun _ => Iff.rfl)
      constructor
      · intro hy
        obtain ⟨m, hm, hmy⟩ := hy
        obtain ⟨g, hg⟩ := hαs (τ.hom.toFun m)
        refine ⟨g, ⟨⟨m, g, hg.symm⟩, hm, rfl⟩, ?_⟩
        rw [hg]
        exact hmy
      · intro hy
        obtain ⟨g, hg, hgy⟩ := hy
        obtain ⟨e, he, heg⟩ := hg
        exact ⟨FiberElem.fst e, he,
          (FiberElem.compat e).trans ((congrArg α.hom.toFun heg).trans hgy)⟩
  -- Part 6 (sharpness)
  · intro G0 Γ0
    refine ⟨?_, ?_, ?_⟩
    · intro h
      obtain ⟨elems, helems⟩ := h
      exact absurd (List.finite_toSet elems) (Set.infinite_of_injective_forall_mem
        (f := fun N : Int => ((N, G0.one) : Int × G0.Carrier))
        (s := {x | x ∈ elems}) (fun a b hab => congrArg Prod.fst hab)
        (fun N => (helems (N, G0.one)).1 rfl))
    · have hm : (subgrpImage (intProdProj G0) (fullLiftSubgrp Γ0)).mem =
          (subgrpImage (intProdProj G0) (zeroLiftSubgrp Γ0)).mem := by
        funext y
        apply propext
        constructor
        · intro hy
          obtain ⟨x, hx, hxy⟩ := hy
          exact ⟨((0 : Int), (intProdProj G0).toFun x), ⟨rfl, hx⟩, hxy⟩
        · intro hy
          obtain ⟨x, hx, hxy⟩ := hy
          obtain ⟨-, hx2⟩ := hx
          exact ⟨x, hx2, hxy⟩
      have ext : ∀ S T : Subgrp G0, S.mem = T.mem → S = T := by
        intro S T h
        obtain ⟨m1, _, _, _⟩ := S
        obtain ⟨m2, _, _, _⟩ := T
        change m1 = m2 at h
        subst h
        rfl
      exact ext _ _ hm
    · intro h
      obtain ⟨h1, -⟩ := h
      obtain ⟨reps, -, hreps⟩ := h1
      have hf : ∀ N : Int, (fun N : Int => N) N ∈ {z | z ∈ reps.map Prod.fst} := by
        intro N
        obtain ⟨r, hr, hm⟩ := hreps ((N, G0.one) : Int × G0.Carrier) Γ0.one_mem
        obtain ⟨-, hz, -⟩ := hm
        have hz' : -Prod.fst r + N = 0 := hz
        have hN : N = Prod.fst r := by omega
        show N ∈ reps.map Prod.fst
        rw [hN]
        exact List.mem_map.2 ⟨r, hr, rfl⟩
      exact absurd (List.finite_toSet (reps.map Prod.fst))
        (Set.infinite_of_injective_forall_mem (f := fun N : Int => N) (fun a b hab => hab) hf)
