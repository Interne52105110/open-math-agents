import OMAStatements.S_mo_270151
import Mathlib

/-!
Pull Lipschitz tests back along each map. Signed averages test the two axes together,
and the minimum of the two distances to the base vanishes on both axes.
-/

open OMA.S_mo_270151 in
theorem OMA.solution : type_of% @OMA.S_mo_270151.main := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro X M x y
    constructor
    · intro f h
      simpa [evalMol,sub_eq_add_neg] using h.2 x y
    · intro K h
      let f := fun a => M.dist a y - M.dist M.base y
      have hf : IsLip0Unit M f := by
        refine ⟨sub_self _,?_⟩
        intro a b
        dsimp [f]
        rw [abs_le]
        constructor <;> linarith [M.dist_triangle a b y,M.dist_triangle b a y,M.dist_symm a b]
      have e := (le_abs_self _).trans (h f hf)
      simp [evalMol,f,M.dist_self] at e
      linarith
  · intro X Y A B T C hc ht hl l K hk f hf
    let g := fun a => f (T a) / C
    have hg : IsLip0Unit A g := by
      refine ⟨by simp [g,ht,hf.1],?_⟩
      intro a b
      dsimp [g]
      rw [← sub_div,abs_div,abs_of_nonneg hc]
      rcases hc.eq_or_lt with h|h
      · rw [← h,div_zero]
        exact A.dist_nonneg _ _
      · rw [div_le_iff₀ h,mul_comm]
        exact (hf.2 _ _).trans (hl a b)
    have e (a : X) : f (T a) = C * g a := by
      rcases hc.eq_or_lt with h|h
      · have d := hl a A.base
        rw [← h,zero_mul] at d
        rw [B.eq_of_dist_zero _ _ (le_antisymm d (B.dist_nonneg _ _)),ht,hf.1,← h,zero_mul]
      · exact (mul_div_cancel₀ _ h.ne').symm
    have eq (m : Molecule X) : evalMol f (pushMol T m) = C * evalMol g m := by
      induction m with
      | nil => simp [pushMol,evalMol]
      | cons p m ih =>
        rcases p with ⟨c,a⟩
        simp only [pushMol,List.map_cons,evalMol] at *
        rw [ih,e]
        ring
    rw [eq,abs_mul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (hk g hg) hc
  · intro X Y A B
    let M := prodMaxMetric A B
    have exx (T : X → X × Y) (f : X × Y → ℝ) (l : Molecule X) :
        evalMol f (pushMol T l) = evalMol (fun a => f (T a)) l := by
      induction l with
      | nil => rfl
      | cons p l ih =>
        rcases p with ⟨c,a⟩
        simp only [pushMol,List.map_cons,evalMol] at *
        rw [ih]
    have eyy (T : Y → X × Y) (f : X × Y → ℝ) (l : Molecule Y) :
        evalMol f (pushMol T l) = evalMol (fun a => f (T a)) l := by
      induction l with
      | nil => rfl
      | cons p l ih =>
        rcases p with ⟨c,a⟩
        simp only [pushMol,List.map_cons,evalMol] at *
        rw [ih]
    have lx (f : X × Y → ℝ) (h : IsLip0Unit M f) :
        IsLip0Unit A (fun x => f (incl₁ B x)) := by
      refine ⟨h.1,fun x y => (h.2 _ _).trans ?_⟩
      exact max_le le_rfl ((B.dist_self _).le.trans (A.dist_nonneg _ _))
    have ly (f : X × Y → ℝ) (h : IsLip0Unit M f) :
        IsLip0Unit B (fun y => f (incl₂ A y)) := by
      refine ⟨h.1,fun x y => (h.2 _ _).trans ?_⟩
      exact max_le ((A.dist_self _).le.trans (B.dist_nonneg _ _)) le_rfl
    have px (T : (X × Y) → X) (f : X → ℝ) (l : Molecule (X × Y)) :
        evalMol f (pushMol T l) = evalMol (fun a => f (T a)) l := by
      induction l with
      | nil => rfl
      | cons p l ih =>
        rcases p with ⟨c,a⟩
        simp only [pushMol,List.map_cons,evalMol] at *
        rw [ih]
    have py (T : (X × Y) → Y) (f : Y → ℝ) (l : Molecule (X × Y)) :
        evalMol f (pushMol T l) = evalMol (fun a => f (T a)) l := by
      induction l with
      | nil => rfl
      | cons p l ih =>
        rcases p with ⟨c,a⟩
        simp only [pushMol,List.map_cons,evalMol] at *
        rw [ih]
    have ix (l : Molecule X) (K : ℝ) : KRBound A l K ↔ KRBound M (pushMol (incl₁ B) l) K := by
      constructor
      · intro h f hf
        rw [exx]
        exact h _ (lx f hf)
      · intro h f hf
        have e := h (fun p => f p.1) ⟨hf.1,fun a b => (hf.2 _ _).trans (le_max_left _ _)⟩
        rw [exx] at e
        exact e
    have iy (l : Molecule Y) (K : ℝ) : KRBound B l K ↔ KRBound M (pushMol (incl₂ A) l) K := by
      constructor
      · intro h f hf
        rw [eyy]
        exact h _ (ly f hf)
      · intro h f hf
        have e := h (fun p => f p.2) ⟨hf.1,fun a b => (hf.2 _ _).trans (le_max_right _ _)⟩
        rw [eyy] at e
        exact e
    refine ⟨ix,iy,?_,?_,?_⟩
    · intro l
      simp only [pushMol,List.map_map]
      rfl
    · intro l K h
      apply (ix _ _).mp
      intro f hf
      rw [px]
      exact h _ ⟨hf.1,fun a b => (hf.2 _ _).trans (le_max_left _ _)⟩
    · intro l K h
      apply (iy _ _).mp
      intro f hf
      rw [py]
      exact h _ ⟨hf.1,fun a b => (hf.2 _ _).trans (le_max_right _ _)⟩
  · intro X Y A B l k R S
    let M := prodMaxMetric A B
    have exx (T : X → X × Y) (f : X × Y → ℝ) (l : Molecule X) :
        evalMol f (pushMol T l) = evalMol (fun a => f (T a)) l := by
      induction l with
      | nil => rfl
      | cons p l ih =>
        rcases p with ⟨c,a⟩
        simp only [pushMol,List.map_cons,evalMol] at *
        rw [ih]
    have eyy (T : Y → X × Y) (f : X × Y → ℝ) (l : Molecule Y) :
        evalMol f (pushMol T l) = evalMol (fun a => f (T a)) l := by
      induction l with
      | nil => rfl
      | cons p l ih =>
        rcases p with ⟨c,a⟩
        simp only [pushMol,List.map_cons,evalMol] at *
        rw [ih]
    have lx (f : X × Y → ℝ) (h : IsLip0Unit M f) :
        IsLip0Unit A (fun x => f (incl₁ B x)) := by
      refine ⟨h.1,fun x y => (h.2 _ _).trans ?_⟩
      exact max_le le_rfl ((B.dist_self _).le.trans (A.dist_nonneg _ _))
    have ly (f : X × Y → ℝ) (h : IsLip0Unit M f) :
        IsLip0Unit B (fun y => f (incl₂ A y)) := by
      refine ⟨h.1,fun x y => (h.2 _ _).trans ?_⟩
      exact max_le ((A.dist_self _).le.trans (B.dist_nonneg _ _)) le_rfl
    have app (f : X × Y → ℝ) (l k : Molecule (X × Y)) :
        evalMol f (l ++ k) = evalMol f l + evalMol f k := by
      induction l with
      | nil => simp [evalMol]
      | cons p l ih =>
        rcases p with ⟨c,a⟩
        simp only [List.cons_append,evalMol,ih,add_assoc]
    dsimp only [addMol]
    constructor
    · intro h t f hf
      rw [app,exx,eyy]
      exact (abs_add_le _ _).trans (add_le_add (h _ (lx f hf)) (t _ (ly f hf)))
    · intro K h f g hf hg
      have bound (a b : ℝ) (ha : |a| = 1) (hb : |b| = 1) :
          (a * evalMol f l + b * evalMol g k) / 2 ≤ K := by
        let F := fun p : X × Y => (a * f p.1 + b * g p.2) / 2
        have H : IsLip0Unit M F := by
          refine ⟨?_,?_⟩
          · change (a * f A.base + b * g B.base) / 2 = 0
            simp [hf.1,hg.1]
          intro p q
          have u : |a * (f p.1 - f q.1)| ≤ M.dist p q := by
            rw [abs_mul,ha,one_mul]
            exact (hf.2 _ _).trans (le_max_left _ _)
          have v : |b * (g p.2 - g q.2)| ≤ M.dist p q := by
            rw [abs_mul,hb,one_mul]
            exact (hg.2 _ _).trans (le_max_right _ _)
          dsimp [F]
          rw [abs_le] at u v ⊢
          constructor <;> linarith
        have u (m : Molecule X) : evalMol F (pushMol (incl₁ B) m) = a * evalMol f m / 2 := by
          rw [exx]
          induction m with
          | nil => simp [evalMol]
          | cons p m ih =>
            rcases p with ⟨c,x⟩
            rw [evalMol,ih,evalMol]
            simp only [F,incl₁,hg.1]
            ring
        have v (m : Molecule Y) : evalMol F (pushMol (incl₂ A) m) = b * evalMol g m / 2 := by
          rw [eyy]
          induction m with
          | nil => simp [evalMol]
          | cons p m ih =>
            rcases p with ⟨c,y⟩
            rw [evalMol,ih,evalMol]
            simp only [F,incl₂,hf.1]
            ring
        have t := (le_abs_self _).trans (h F H)
        rw [app,u,v,← add_div] at t
        exact t
      have sign (x : ℝ) : ∃ a : ℝ, |a| = 1 ∧ |x| = a*x := by
        rcases le_total 0 x with e|e
        · exact ⟨1,abs_one,by rw [abs_of_nonneg e,one_mul]⟩
        · exact ⟨-1,by norm_num,by rw [abs_of_nonpos e,neg_one_mul]⟩
      obtain ⟨a,ha,ea⟩ := sign (evalMol f l)
      obtain ⟨b,hb,eb⟩ := sign (evalMol g k)
      rw [ea,eb]
      exact bound a b ha hb
  · let M := prodMaxMetric twoPointMetric twoPointMetric
    let x := (true,false)
    let y := (false,true)
    have d : M.dist x y = 1 := by norm_num [M,x,y,prodMaxMetric,twoPointMetric]
    have dx : M.dist x M.base = 1 := by norm_num [M,x,prodMaxMetric,twoPointMetric]
    have dy : M.dist y M.base = 1 := by norm_num [M,y,prodMaxMetric,twoPointMetric]
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · intro f h
      change |1*f x + (-1*f y + 0)| ≤ 1
      simpa [sub_eq_add_neg] using (h.2 x y).trans d.le
    · intro K h
      let f := fun p : Bool × Bool => if p.1 then (1 : ℝ) else 0
      have hf : IsLip0Unit M f := by
        refine ⟨rfl,?_⟩
        rintro ⟨a,b⟩ ⟨c,e⟩
        apply le_trans _ (le_max_left _ _)
        cases a <;> cases c <;> norm_num [f,twoPointMetric]
      have e := h f hf
      change |1*(1:ℝ) + (-1*0 + 0)| ≤ K at e
      norm_num at e
      exact e
    · intro f h
      change |1*f x + (1*f y + 0)| ≤ 2
      have a := h.2 x M.base
      have b := h.2 y M.base
      rw [h.1,sub_zero,dx] at a
      rw [h.1,sub_zero,dy] at b
      rw [one_mul,one_mul,add_zero]
      exact (abs_add_le _ _).trans (by linarith)
    · intro K h
      have hf : IsLip0Unit M (fun p => M.dist p M.base) := by
        refine ⟨M.dist_self _,?_⟩
        intro a b
        rw [abs_le]
        constructor <;> linarith [M.dist_triangle a b M.base,M.dist_triangle b a M.base,M.dist_symm a b]
      have e := h _ hf
      change |1*M.dist x M.base + (1*M.dist y M.base + 0)| ≤ K at e
      rw [dx,dy] at e
      norm_num at e
      exact e
  · intro X Y A B x y l k K
    let M := prodMaxMetric A B
    let f := fun p : X × Y => min (A.dist p.1 A.base) (B.dist p.2 B.base)
    have aux (p q : X × Y) : f p - f q ≤ M.dist p q := by
      dsimp [f,M,prodMaxMetric]
      rcases le_total (A.dist q.1 A.base) (B.dist q.2 B.base) with h|h
      · rw [min_eq_left h]
        apply le_trans _ (le_max_left _ _)
        exact sub_le_iff_le_add.mpr ((min_le_left _ _).trans (A.dist_triangle _ _ _))
      · rw [min_eq_right h]
        apply le_trans _ (le_max_right _ _)
        exact sub_le_iff_le_add.mpr ((min_le_right _ _).trans (B.dist_triangle _ _ _))
    have hf : IsLip0Unit M f := by
      refine ⟨by simp [f,M,prodMaxMetric,A.dist_self,B.dist_self],?_⟩
      intro p q
      rw [abs_le]
      exact ⟨by linarith [aux q p,M.dist_symm p q],aux p q⟩
    have app (f : X × Y → ℝ) (l k : Molecule (X × Y)) :
        evalMol f (l ++ k) = evalMol f l + evalMol f k := by
      induction l with
      | nil => simp [evalMol]
      | cons p l ih =>
        rcases p with ⟨c,a⟩
        simp only [List.cons_append,evalMol,ih,add_assoc]
    have u (m : Molecule X) : evalMol f (negMol (pushMol (incl₁ B) m)) = 0 := by
      induction m with
      | nil => rfl
      | cons p m ih =>
        rcases p with ⟨c,a⟩
        simp only [negMol,pushMol,List.map_cons,evalMol] at *
        rw [ih]
        simp [f,incl₁,B.dist_self,min_eq_right (A.dist_nonneg _ _)]
    have v (m : Molecule Y) : evalMol f (negMol (pushMol (incl₂ A) m)) = 0 := by
      induction m with
      | nil => rfl
      | cons p m ih =>
        rcases p with ⟨c,a⟩
        simp only [negMol,pushMol,List.map_cons,evalMol] at *
        rw [ih]
        simp [f,incl₂,A.dist_self,min_eq_left (B.dist_nonneg _ _)]
    intro _ axes h
    have e := (le_abs_self _).trans (h f hf)
    simp only [axes,addMol,negMol,List.map_append,List.cons_append,List.nil_append,evalMol] at e
    unfold negMol at u v
    rw [app,u,v,one_mul,add_zero,add_zero] at e
    exact e
