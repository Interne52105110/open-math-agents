import OMAStatements.S_mo_97284
import Mathlib

/-!
The stabilizer of infinity preserves the center of the five finite points.
Use six representatives for the image of infinity, then count ordered triples
using sharp triple transitivity and divide by the stabilizer size.
-/

open OnePoint Complex OMA.S_mo_97284 in
theorem OMA.solution : type_of% @OMA.S_mo_97284.main := by
  classical
  let Z : OnePoint ℂ := ↑(0 : ℂ)
  let E : OnePoint ℂ := ↑(1 : ℂ)
  let A (g : GL (Fin 2) ℂ) (x : OnePoint ℂ) := g • x
  let S := {f ∈ moebius | f '' X0 = X0}
  have inj (g : GL (Fin 2) ℂ) : Function.Injective (A g) := MulAction.injective g
  have act (g h : GL (Fin 2) ℂ) : A (g * h) = A g ∘ A h := funext fun _ => mul_smul _ _ _
  have cancel (g : GL (Fin 2) ℂ) (x : OnePoint ℂ) : A g⁻¹ (A g x) = x := inv_smul_smul g x
  have cancel' (g : GL (Fin 2) ℂ) (x : OnePoint ℂ) : A g (A g⁻¹ x) = x := smul_inv_smul g x
  have mk (a b c d : ℂ) (h : a*d-b*c ≠ 0) :
      ∃ g : GL (Fin 2) ℂ, (g : Matrix (Fin 2) (Fin 2) ℂ) = !![a,b;c,d] :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ (by simpa [Matrix.det_fin_two] using h), rfl⟩
  have aff (g : GL (Fin 2) ℂ) (hg : A g ∞ = ∞) :
      ∃ a b : ℂ, ∀ z : ℂ, A g ↑z = ↑(a*z+b) := by
    have hc := smul_infty_eq_self_iff.mp hg
    have hd : g 1 1 ≠ 0 := by
      intro h
      exact g.det_ne_zero (by simp [Matrix.det_fin_two, hc, h])
    refine ⟨g 0 0 / g 1 1, g 0 1 / g 1 1, fun z => ?_⟩
    simp [A, smul_some_eq_ite, hc, hd, add_div, div_mul_eq_mul_div]
  have normalize (x y z : OnePoint ℂ) (h : x ≠ y) (i : x ≠ z) (j : y ≠ z) :
      ∃ g : GL (Fin 2) ℂ, A g x = ∞ ∧ A g y = Z ∧ A g z = E := by
    obtain ⟨g,hg⟩ : ∃ g : GL (Fin 2) ℂ, A g x = ∞ := by
      cases x with
      | infty => exact ⟨1, one_smul _ _⟩
      | coe x =>
        obtain ⟨g,hg⟩ := mk 0 1 1 (-x) (by simp)
        exact ⟨g, by simp [A, smul_some_eq_ite, hg]⟩
    have hy : A g y ≠ ∞ := hg ▸ (inj g).ne h.symm
    have hz : A g z ≠ ∞ := hg ▸ (inj g).ne i.symm
    have hj := (inj g).ne j
    generalize hu : A g y = u at hy hj
    generalize hw : A g z = v at hz hj
    cases u with
    | infty => exact (hy rfl).elim
    | coe u =>
      cases v with
      | infty => exact (hz rfl).elim
      | coe v =>
        have hv : v-u ≠ 0 := sub_ne_zero.mpr (fun e => hj (coe_eq_coe.mpr e.symm))
        obtain ⟨k,hk⟩ := mk 1 (-u) 0 (v-u) (by simpa using hv)
        refine ⟨k*g, ?_⟩
        rw [act]
        simp only [Function.comp_apply, hg, hu, hw]
        simp [A, smul_infty_eq_ite, smul_some_eq_ite, hk, hv, Z, E, ← sub_eq_add_neg]
  have rigid (g : GL (Fin 2) ℂ) (hi : A g ∞ = ∞) (hz : A g Z = Z) (he : A g E = E) :
      ∀ x, A g x = x := by
    obtain ⟨a,b,h⟩ := aff g hi
    have hb : b = 0 := by simpa [Z, h] using hz
    have ha : a = 1 := by simpa [E, h, hb] using he
    intro x
    cases x with
    | infty => exact hi
    | coe x => simp [h, ha, hb]
  have un : (1 : ℂ) ∈ U4 := by simp [U4]
  have nu (u : ℂ) (h : u ∈ U4) : u ≠ 0 := by
    simp only [U4, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp
  have invu (u : ℂ) (h : u ∈ U4) : u⁻¹ ∈ U4 := by
    simp only [U4, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl <;> simp [U4]
  have mu (u v : ℂ) (h : u ∈ U4) (k : v ∈ U4) : u*v ∈ U4 := by
    simp only [U4, Set.mem_insert_iff, Set.mem_singleton_iff] at h k
    rcases h with rfl | rfl | rfl | rfl <;> rcases k with rfl | rfl | rfl | rfl <;>
      simp [U4]
  have mem (z : ℂ) : (↑z : OnePoint ℂ) ∈ X0 ↔ z = 0 ∨ z ∈ U4 := by simp [X0, U4]
  have inf : (∞ : OnePoint ℂ) ∈ X0 := by simp [X0]
  have fin : X0.Finite := by unfold X0; toFinite_tac
  have cardU : U4.ncard = 4 := by
    norm_num [U4, Set.ncard_insert_of_notMem, Complex.ext_iff]
  have cardX : X0.ncard = 6 := by
    norm_num [X0, Set.ncard_insert_of_notMem, Complex.ext_iff]
  have stable (g : GL (Fin 2) ℂ) (h : Set.MapsTo (A g) X0 X0) : A g '' X0 = X0 :=
    Set.eq_of_subset_of_ncard_le (Set.image_subset_iff.mpr h)
      (Set.ncard_image_of_injective X0 (inj g)).ge fin
  have scale (g : GL (Fin 2) ℂ) (hg : A g '' X0 = X0) (hi : A g ∞ = ∞) :
      ∃ u ∈ U4, ∀ z : ℂ, A g ↑z = ↑(u*z) := by
    obtain ⟨a,b,h⟩ := aff g hi
    have maps (z : ℂ) (hz : z = 0 ∨ z ∈ U4) : a*z+b = 0 ∨ a*z+b ∈ U4 :=
by
        apply (mem _).mp
        rw [← h, ← hg]
        exact Set.mem_image_of_mem _ ((mem z).mpr hz)
    have hb : b = 0 := by
      by_contra hb
      have bu : b ∈ U4 := by simpa [hb] using maps 0 (.inl rfl)
      have ex : Z ∈ A g '' X0 := by rw [hg]; exact (mem 0).mpr (.inl rfl)
      obtain ⟨x,hx,hxz⟩ := ex
      cases x with
      | infty => exact infty_ne_coe _ (hi.symm.trans hxz)
      | coe x =>
        have e : a*x+b = 0 := coe_eq_coe.mp ((h x).symm.trans hxz)
        have hn := maps (-x) (by
          rcases (mem x).mp hx with rfl | hu
          · simp
          · exact .inr (by simpa using mu (-1) x (by simp [U4]) hu))
        rw [show a * -x + b = 2*b by linear_combination -e] at hn
        have normu (t : ℂ) (ht : t ∈ U4) : ‖t‖ = 1 := by
          simp only [U4, Set.mem_insert_iff, Set.mem_singleton_iff] at ht
          rcases ht with rfl | rfl | rfl | rfl <;> simp
        have bad := normu _ (hn.resolve_left (mul_ne_zero (by norm_num) hb))
        norm_num [norm_mul, normu b bu] at bad
    have ha : a ≠ 0 := by
      intro e
      exact one_ne_zero (coe_eq_coe.mp (inj g (show A g ↑(1:ℂ) = A g ↑(0:ℂ) by simp [h,e])))
    exact ⟨a, by simpa [hb,ha] using maps 1 (.inr un), fun z => by simp [h,hb]⟩
  have back (g : GL (Fin 2) ℂ) (X Y : Set (OnePoint ℂ)) (h : A g '' X = Y) : A g⁻¹ '' Y = X := by
    rw [← h, Set.image_image]
    simp [cancel]
  have compare (g k : GL (Fin 2) ℂ) (hg : A g '' X0 = X0) (hk : A k '' X0 = X0)
      (e : A g ∞ = A k ∞) :
      ∃ u ∈ U4, ∀ z : ℂ, A g ↑z = A k ↑(u*z) := by
    obtain ⟨u,hu,h⟩ := scale (k⁻¹*g) (by rw [act, Set.image_comp, hg, back k _ _ hk])
      (by rw [act, Function.comp_apply, e, cancel])
    refine ⟨u,hu,fun z => ?_⟩
    rw [← h, act, Function.comp_apply, cancel']
  let B (x : OnePoint ℂ) (w : ℂ) (f : OnePoint ℂ → OnePoint ℂ) :=
    f ∞ = x ∧ (if x = ∞ ∨ x = Z then f E = ↑w else f ↑w = ∞)
  have diag (g : GL (Fin 2) ℂ) (u : ℂ) (hu : u ∈ U4) (h : g.val = !![u,0;0,1]) :
      A g '' X0 = X0 ∧ B ∞ u (A g) := by
    have hi : A g ∞ = ∞ := by simp [A, smul_infty_eq_ite,h]
    have he (z : ℂ) : A g ↑z = ↑(u*z) := by simp [A, smul_some_eq_ite,h]
    refine ⟨stable g ?_, by simp [B,hi,E,he]⟩
    intro x hx
    cases x with
    | infty => rwa [hi]
    | coe x =>
      rw [he, mem]
      rcases (mem x).mp hx with rfl | k
      · simp
      · exact .inr (mu _ _ hu k)
  have anti (g : GL (Fin 2) ℂ) (u : ℂ) (hu : u ∈ U4) (h : g.val = !![0,u;1,0]) :
      A g '' X0 = X0 ∧ B Z u (A g) := by
    have hi : A g ∞ = Z := by simp [A, smul_infty_eq_ite,h,Z]
    refine ⟨stable g ?_, by simp [B,E,A,smul_some_eq_ite,smul_infty_eq_ite,h,Z]⟩
    intro x hx
    cases x with
    | infty => rw [hi]; exact (mem 0).mpr (.inl rfl)
    | coe x =>
      rcases (mem x).mp hx with rfl | k
      · simpa [A,smul_some_eq_ite,h] using inf
      · simpa [A,smul_some_eq_ite,h,nu x k,div_eq_mul_inv] using
          (mem _).mpr (.inr (mu _ _ hu (invu x k)))
  have mixed (g : GL (Fin 2) ℂ) (u w : ℂ) (hu : u ∈ U4) (hw : w ∈ U4)
      (h : g.val = !![u,u*w;1,-w]) : A g '' X0 = X0 ∧ B ↑u w (A g) := by
    have hi : A g ∞ = ↑u := by simp [A, smul_infty_eq_ite,h]
    have pole : A g ↑w = ∞ := by simp [A, smul_some_eq_ite,h]
    refine ⟨stable g ?_, by simp [B,hi,Z,nu u hu,pole]⟩
    have wn := nu w hw
    have ev (z t : ℂ) (ht : t = 0 ∨ t ∈ U4) (hn : z-w ≠ 0)
        (eq : u*z+u*w = t*(z-w)) : A g ↑z ∈ X0 := by
      have e : A g ↑z = ↑t := by
        simp [A,smul_some_eq_ite,h,← sub_eq_add_neg,hn,eq]
      rw [e,mem]
      exact ht
    intro x hx
    cases x with
    | infty => rw [hi]; exact (mem u).mpr (.inr hu)
    | coe z =>
      rcases (mem z).mp hx with rfl | hz
      · exact ev 0 (-u) (.inr (by simpa using mu (-1) u (by simp [U4]) hu))
          (by simp [wn]) (by ring)
      have hd := mu _ _ hz (invu w hw)
      rw [← div_eq_mul_inv] at hd
      simp only [U4, Set.mem_insert_iff, Set.mem_singleton_iff, div_eq_iff wn] at hd
      rcases hd with hd | hd | hd | hd <;> subst z
      · rw [one_mul, pole]; exact inf
      · exact ev _ 0 (.inl rfl) (by
          intro e
          apply (show (-1:ℂ) ≠ 1 by norm_num)
          apply mul_right_cancel₀ wn
          linear_combination e) (by ring)
      · exact ev _ (u * -I) (.inr (mu _ _ hu (by simp [U4]))) (by
          intro e
          apply (show I ≠ 1 by norm_num [Complex.ext_iff])
          apply mul_right_cancel₀ wn
          linear_combination e) (by linear_combination u*w*I_sq)
      · exact ev _ (u * I) (.inr (mu _ _ hu (by simp [U4]))) (by
          intro e
          apply (show -I ≠ 1 by norm_num [Complex.ext_iff])
          apply mul_right_cancel₀ wn
          linear_combination e) (by linear_combination u*w*I_sq)
  have reps (x : OnePoint ℂ) (hx : x ∈ X0) (w : ℂ) (hw : w ∈ U4) :
      ∃ g : GL (Fin 2) ℂ, g.val ∈ octahedral ∧ A g '' X0 = X0 ∧ B x w (A g) := by
    have wn := nu w hw
    cases x with
    | infty =>
      obtain ⟨g,hg⟩ := mk w 0 0 1 (by simpa using wn)
      exact ⟨g, ⟨w,hw,1,un,.inl hg⟩, diag g w hw hg⟩
    | coe u =>
      rcases (mem u).mp hx with rfl | hu
      · obtain ⟨g,hg⟩ := mk 0 w 1 0 (by simpa using wn)
        exact ⟨g, ⟨w,hw,1,un,.inr (.inl hg)⟩, anti g w hw hg⟩
      · obtain ⟨g,hg⟩ := mk u (u*w) 1 (-w) (by
          rw [show u * -w - u*w*1 = -2*u*w by ring]
          exact mul_ne_zero (mul_ne_zero (by norm_num) (nu u hu)) wn)
        exact ⟨g, ⟨u,hu,w,hw,.inr (.inr hg)⟩, mixed g u w hu hw hg⟩
  let T := X0 ×ˢ U4
  choose R hr hs hb using fun t : T => reps t.val.1 t.property.1 t.val.2 t.property.2
  let F (t : T) := A (R t)
  have fi : Function.Injective F := by
    intro t s e
    have h : B t.val.1 t.val.2 (F s) := e ▸ (show B _ _ (F t) from hb t)
    have k : B s.val.1 s.val.2 (F s) := hb s
    have hx := h.1.symm.trans k.1
    apply Subtype.ext
    refine Prod.ext hx ?_
    have a := h.2
    have b := k.2
    rw [hx] at a
    split at a <;> rename_i hh
    · rw [if_pos hh] at b
      exact coe_eq_coe.mp (a.symm.trans b)
    · rw [if_neg hh] at b
      exact coe_eq_coe.mp (inj (R s) (a.trans b.symm))
  have onto (g : GL (Fin 2) ℂ) (hg : A g '' X0 = X0) : ∃ t, F t = A g := by
    let x := A g ∞
    have hx : x ∈ X0 := by rw [← hg]; exact Set.mem_image_of_mem _ inf
    let t : T := ⟨(x,1),hx,un⟩
    have ht : B x 1 (A (R t)) := hb t
    obtain ⟨u,hu,h⟩ := compare g (R t) hg (hs t) ht.1.symm
    obtain ⟨w,hw,b⟩ : ∃ w ∈ U4, B x w (A g) := by
      by_cases c : x = ∞ ∨ x = Z
      · have d : A g E ∈ X0 := by
          rw [← hg]
          exact Set.mem_image_of_mem _ ((mem 1).mpr (.inr un))
        have nz : A g E ≠ Z := by
          rcases c with c | c
          · have hz : A (R t) Z = Z := by
              obtain ⟨v,_,hv⟩ := scale _ (hs t) (ht.1.trans c)
              simp [Z,hv]
            unfold E
            rw [h,← hz]
            exact (inj _).ne (by simp [Z,nu u hu])
          · change A g ∞ = Z at c
            rw [← c]
            exact (inj _).ne (coe_ne_infty _)
        have ni : A g E ≠ ∞ := by
          rcases c with c | c
          · change A g ∞ = ∞ at c
            rw [← c]
            exact (inj _).ne (coe_ne_infty _)
          · have hz : A (R t) Z = ∞ := by
              obtain ⟨k,hk⟩ := mk 0 1 1 0 (by norm_num)
              obtain ⟨v,_,hv⟩ := compare (R t) k (hs t) (anti k 1 un hk).1
                ((ht.1.trans c).trans (anti k 1 un hk).2.1.symm)
              unfold Z
              rw [hv,mul_zero]
              simp [A,smul_some_eq_ite,hk]
            unfold E
            rw [h,← hz]
            exact (inj _).ne (by simp [Z,nu u hu])
        generalize he : A g E = y at d nz ni
        cases y with
        | infty => exact (ni rfl).elim
        | coe w =>
          exact ⟨w, ((mem w).mp d).resolve_left (fun eq => nz (coe_eq_coe.mpr eq)),
            rfl, by rw [if_pos c]; exact he⟩
      · refine ⟨u⁻¹,invu _ hu,rfl,?_⟩
        rw [if_neg c,h,mul_inv_cancel₀ (nu u hu)]
        have d := ht.2
        rwa [if_neg c] at d
    let s : T := ⟨(x,w),hx,hw⟩
    have k : B x w (A (R s)) := hb s
    obtain ⟨v,_,hv⟩ := compare g (R s) hg (hs s) (b.1.trans k.1.symm)
    have ev := b.2
    have ek := k.2
    have ve : v = 1 := by
      split at ev <;> rename_i c
      · rw [if_pos c] at ek
        unfold E at ev
        rw [hv,mul_one] at ev
        exact coe_eq_coe.mp (inj _ (ev.trans ek.symm))
      · rw [if_neg c] at ek
        rw [hv] at ev
        exact mul_right_cancel₀ (nu w hw)
          ((coe_eq_coe.mp (inj _ (ev.trans ek.symm))).trans (one_mul w).symm)
    refine ⟨s,?_⟩
    funext y
    cases y with
    | infty => exact k.1.trans b.1.symm
    | coe y => rw [hv,ve,one_mul]
  have sr : S = Set.range F := by
    ext f
    constructor
    · rintro ⟨⟨g,rfl⟩,hg⟩
      exact onto g hg
    · rintro ⟨t,rfl⟩
      exact ⟨⟨R t,rfl⟩, hs t⟩
  have cs : S.ncard = 24 := by
    rw [sr, Set.ncard_range_of_injective fi, Nat.card_coe_set_eq]
    change (X0 ×ˢ U4).ncard = 24
    rw [Set.ncard_prod, cardX, cardU]
  refine ⟨?_,cs,?_⟩
  · change S = _
    apply Set.Subset.antisymm
    · rw [sr]
      rintro _ ⟨t,rfl⟩
      exact ⟨R t,hr t,rfl⟩
    · rintro _ ⟨g,⟨u,hu,w,hw,hg⟩,rfl⟩
      refine ⟨⟨g,rfl⟩,?_⟩
      rcases hg with h | h | h
      · exact (diag g u hu h).1
      · exact (anti g u hu h).1
      · exact (mixed g u w hu hw h).1
  intro a b c hab hac hbc
  let Y := {y ∈ configs | a ∈ y ∧ b ∈ y ∧ c ∈ y}
  let v : Fin 3 → OnePoint ℂ := ![a,b,c]
  have vi : Function.Injective v := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [v,hab,hac,hbc,hab.symm,hac.symm,hbc.symm]
  obtain ⟨l,la,lb,lc⟩ := normalize a b c hab hac hbc
  have unique (g k : GL (Fin 2) ℂ) (h : ∀ i, A g (v i) = A k (v i)) : A g = A k := by
    let d := l * (k⁻¹ * (g * l⁻¹))
    have fix (i : Fin 3) : A d (A l (v i)) = A l (v i) := by
      simp only [d,act,Function.comp_apply,cancel,h i]
    have hd := rigid d (la ▸ (show A d (A l a) = A l a from fix 0))
      (lb ▸ (show A d (A l b) = A l b from fix 1))
      (lc ▸ (show A d (A l c) = A l c from fix 2))
    funext x
    have r := hd (A l x)
    simp only [d,act,Function.comp_apply,cancel] at r
    exact (cancel' k (A g x)).symm.trans (congrArg (A k) (inj l r))
  have pick (y : Y) : ∃ k : GL (Fin 2) ℂ, A k '' y.val = X0 := by
    obtain ⟨f,⟨g,rfl⟩,e⟩ := y.property.1
    exact ⟨g⁻¹,back g _ _ e.symm⟩
  choose K hk using pick
  have rep (s : S) : ∃ g : GL (Fin 2) ℂ, A g = s.val := s.property.1
  choose L hl using rep
  let M (p : Y × S) := L p.2 * K p.1
  have img (p : Y × S) : A (M p) '' p.1.val = X0 := by
    unfold M
    rw [act,Set.image_comp,hk,hl]
    exact p.2.property.2
  have vy (y : Y) (i : Fin 3) : v i ∈ y.val := by
    fin_cases i
    · exact y.property.2.1
    · exact y.property.2.2.1
    · exact y.property.2.2.2
  let D (p : Y × S) : Fin 3 ↪ X0 :=
    ⟨fun i => ⟨A (M p) (v i), by
      rw [← img p]
      exact Set.mem_image_of_mem _ (vy _ i)⟩,
      fun _ _ e => vi (inj _ (congrArg Subtype.val e))⟩
  have bij : Function.Bijective D := by
    constructor
    · intro p q e
      have eq := unique (M p) (M q) (fun i =>
        congrArg Subtype.val (DFunLike.congr_fun e i))
      have ey : p.1 = q.1 := by
        apply Subtype.ext
        apply Set.image_injective.mpr (inj (M p))
        rw [img,eq,img]
      apply Prod.ext ey
      apply Subtype.ext
      simp only [M,act,hl,ey] at eq
      funext x
      simpa only [Function.comp_apply,cancel'] using congrFun eq (A (K q.1)⁻¹ x)
    · intro t
      have ne (i j : Fin 3) (h : i ≠ j) : (t i).val ≠ (t j).val :=
        fun e => h (t.injective (Subtype.ext e))
      obtain ⟨k,ka,kb,kc⟩ := normalize _ _ _ (ne 0 1 (by decide)) (ne 0 2 (by decide))
        (ne 1 2 (by decide))
      let g := k⁻¹*l
      have ev (i : Fin 3) : A g (v i) = (t i).val := by
        rw [show A g = _ from act k⁻¹ l, Function.comp_apply]
        apply inj k
        rw [cancel']
        fin_cases i
        · exact la.trans ka.symm
        · exact lb.trans kb.symm
        · exact lc.trans kc.symm
      have inc (i : Fin 3) : v i ∈ A g⁻¹ '' X0 :=
        ⟨(t i).val,(t i).property, by rw [← ev,cancel]⟩
      let y : Y := ⟨A g⁻¹ '' X0, ⟨A g⁻¹,⟨g⁻¹,rfl⟩,rfl⟩,inc 0,inc 1,inc 2⟩
      have gy : A g '' y.val = X0 := by
        change A g '' (A g⁻¹ '' X0) = X0
        rw [Set.image_image]
        simp [cancel']
      let s : S := ⟨A (g*(K y)⁻¹),⟨g*(K y)⁻¹,rfl⟩,by
        rw [act,Set.image_comp,back _ _ _ (hk y),gy]⟩
      refine ⟨(y,s),?_⟩
      ext i
      change A (L s * K y) (v i) = (t i).val
      rw [act,Function.comp_apply,hl]
      change A (g*(K y)⁻¹) _ = _
      rw [act,Function.comp_apply,cancel,ev]
  let _ := fin.fintype
  have cx : Fintype.card X0 = 6 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, cardX]
  have count := Nat.card_congr (Equiv.ofBijective D bij)
  change Nat.card (Y × S) = Nat.card (Fin 3 ↪ X0) at count
  rw [Nat.card_prod,Nat.card_coe_set_eq,Nat.card_coe_set_eq,cs,
    Nat.card_eq_fintype_card,Fintype.card_embedding_eq,cx,Fintype.card_fin] at count
  change Y.ncard = 5
  norm_num [Nat.descFactorial] at count
  omega
