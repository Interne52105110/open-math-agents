import OMAStatements.S_mo_133154
import Mathlib

/-!
Connected simplices map constantly into discrete spaces, and also into stages
by coordinate evaluation. Edges identify every chain value with the terminal
vertex value. A common larger stage then compares each open to the full one.
-/

open OMA.S_mo_133154 in
theorem OMA.solution : type_of% @OMA.S_mo_133154.main := by
  classical
  refine ⟨by norm_num, ?_⟩
  let pt : Simplex 0 := Classical.arbitrary _
  let vertex {J : Type} [Preorder J] (i : J) : Chain i 0 :=
    ⟨OrderHom.const _ i, fun _ => le_rfl⟩
  let ev {J : Type} [Preorder J] (D : Diagram J) (i : J) (x : Holim D) :=
    x.val i 0 (vertex i) pt
  have coord {J : Type} [Preorder J] (D : Diagram J) (i : J) (n : ℕ)
      (c : Chain i n) (t : Simplex n) :
      Continuous (fun x : Holim D => x.val i n c t) := by
    exact (continuous_eval_const t).comp ((continuous_apply c).comp
      ((continuous_apply n).comp ((continuous_apply i).comp continuous_subtype_val)))
  have uniqueVal {J : Type} [Preorder J] (D : Diagram J)
      (hc : ∀ i n (f : C(Simplex n, D.obj i)) (t u : Simplex n), f t = f u)
      (x : Holim D) (i : J) (n : ℕ) (c : Chain i n) (t : Simplex n) :
      x.val i n c t = ev D i x := by
    let edge : Chain i 1 :=
      ⟨⟨fun v => if v = 0 then c.val 0 else i, by
          intro a b hab
          dsimp only
          by_cases ha : a = 0
          · rw [if_pos ha]
            split
            · exact le_rfl
            · exact c.property 0
          · have hb : b ≠ 0 := fun hb => ha (le_antisymm (hab.trans_eq hb) (Fin.zero_le a))
            rw [if_neg ha, if_neg hb]⟩, by
        intro v
        change (if v = 0 then c.val 0 else i) ≤ i
        split
        · exact c.property 0
        · exact le_rfl⟩
    let z : Fin 1 →o Fin (n + 1) := OrderHom.const _ 0
    let a : Fin 1 →o Fin 2 := OrderHom.const _ 0
    let b : Fin 1 →o Fin 2 := OrderHom.const _ 1
    exact (hc i n (x.val i n c) t _).trans ((x.property.1 i 0 n c z pt).symm.trans
      ((x.property.1 i 0 1 edge a pt).trans
        ((hc i 1 (x.val i 1 edge) _ _).trans (x.property.1 i 0 1 edge b pt).symm)))
  have disc {Y : Type} [TopologicalSpace Y] [DiscreteTopology Y]
      (n : ℕ) (f : C(Simplex n, Y)) (t u : Simplex n) : f t = f u :=
    ((IsLocallyConstant.iff_continuous _).mpr f.continuous).apply_eq_of_preconnectedSpace t u
  have inner (k : ℕ) := uniqueVal (openDiagram 2 2 k) (fun _ => disc)
  have outer := uniqueVal (tower 2 2) (by
    intro k n f t u
    apply Subtype.ext
    funext s d c
    apply ContinuousMap.ext
    intro v
    exact disc n ((⟨_, coord (openDiagram 2 2 k) s d c v⟩ :
      C(Stage 2 2 k, Emb (OpenPoints s) 2)).comp f) t u)
  let get (x : TaylorLimit 2 2) (k : ℕ) : Stage 2 2 k := ev (tower 2 2) k x
  let full (k : ℕ) (h : 2 ≤ k) : Opens 2 k := ⟨Finset.univ, by simpa using h⟩
  let point (i : Fin 2) : OpenPoints (full 2 le_rfl) := ⟨i, Finset.mem_univ _⟩
  let read (x : TaylorLimit 2 2) : Emb (OpenPoints (full 2 le_rfl)) 2 :=
    ev (openDiagram 2 2 2) (full 2 le_rfl) (get x 2)
  let inv (x : TaylorLimit 2 2) : Emb (Fin 2) 2 :=
    ⟨fun i => (read x).val (point i), fun _ _ h => congrArg Subtype.val ((read x).property h)⟩
  have compat (x : TaylorLimit 2 2) {k l : ℕ} (h : k ≤ l) :
      stageRestrict h (get x l) = get x k :=
    (x.property.2 l k h 0 (vertex (OrderDual.toDual l)) pt).trans (outer x k 0 _ pt)
  have recover (x : TaylorLimit 2 2) : comparison (inv x) = x := by
    apply Subtype.ext
    funext k n c
    apply ContinuousMap.ext
    intro t
    rw [outer x k n c t]
    change comparisonStage k (inv x) = get x k
    apply Subtype.ext
    funext s d e
    apply ContinuousMap.ext
    intro u
    apply Subtype.ext
    funext i
    change (read x).val (point i.val) = ((get x (OrderDual.ofDual k)).val s d e u).val i
    let l : ℕ := max 2 (OrderDual.ofDual k)
    have h : 2 ≤ l := le_max_left _ _
    have g : OrderDual.ofDual k ≤ l := le_max_right _ _
    let S := includeOpens g s
    have hs : full l h ≤ S := Finset.subset_univ _
    have eq := ((get x l).property.2 (full l h) S hs 0 (vertex (full l h)) pt).trans
      ((inner l (get x l) S 0 _ pt).trans
        (inner l (get x l) S d (includeChain g e) u).symm)
    dsimp only [read]
    erw [← compat x h, ← compat x g]
    exact congrArg (fun y : Emb (OpenPoints S) 2 => y.val ⟨i.val, i.property⟩) eq
  have cont : Continuous read :=
    (coord (openDiagram 2 2 2) (full 2 le_rfl) 0 (vertex _) pt).comp
      (coord (tower 2 2) (OrderDual.toDual 2) 0 (vertex _) pt)
  refine ⟨{ toFun := comparison
            invFun := inv
            left_inv := fun _ => rfl
            right_inv := recover
            continuous_toFun := continuous_of_discreteTopology
            continuous_invFun := ?_ }, fun _ => rfl⟩
  exact Continuous.subtype_mk (continuous_pi fun i =>
    (continuous_apply (point i)).comp (continuous_subtype_val.comp cont)) _
