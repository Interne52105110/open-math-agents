import OMAStatements.S_mo_303127
import Mathlib

/-!
Yoneda argument. A classical representation `r` gives the points representation
`(g, v) ↦ (x ↦ r (g x, v x))`. Conversely a points representation `p` is determined by
its value on the universal pair `(fst, snd)` over `G × V`, by naturality along `(g, v)`;
this value is a classical representation (evaluate the axioms of `p` on suitable
products at suitable points), and the two constructions are mutually inverse.
-/

theorem OMA.solution : type_of% @OMA.S_mo_303127.main := by
  intro K G V _ _ _ _ _ _ _
  have Y : ∀ (p : OMA.S_mo_303127.PointsRep K G V) {X} [TopologicalSpace X] (g : C(X, G))
      (v : C(X, V)) (x : X),
      p.act X g v x = (p.act (G × V) ContinuousMap.fst ContinuousMap.snd) (g x, v x) := by
    intro p X _ g v x
    have h := p.naturality (g.prodMk v) ContinuousMap.fst ContinuousMap.snd
    have hg : (ContinuousMap.fst : C(G × V, G)).comp (g.prodMk v) = g :=
      ContinuousMap.ext fun _ => rfl
    have hv : (ContinuousMap.snd : C(G × V, V)).comp (g.prodMk v) = v :=
      ContinuousMap.ext fun _ => rfl
    rw [hg, hv] at h
    exact (DFunLike.congr_fun h x).symm
  have Ψunit : ∀ (p : OMA.S_mo_303127.PointsRep K G V) (v : V),
      (p.act (G × V) ContinuousMap.fst ContinuousMap.snd) (1, v) = v := by
    intro p v
    have h := Y p (1 : C(V, G)) (ContinuousMap.id V) v
    rw [p.unit_act] at h
    exact h.symm
  have Ψmul : ∀ (p : OMA.S_mo_303127.PointsRep K G V) (g h : G) (v : V),
      (p.act (G × V) ContinuousMap.fst ContinuousMap.snd) (g * h, v) =
        (p.act (G × V) ContinuousMap.fst ContinuousMap.snd)
          (g, (p.act (G × V) ContinuousMap.fst ContinuousMap.snd) (h, v)) := by
    intro p g h v
    let a : C(G × G × V, G) := ContinuousMap.fst
    let b : C(G × G × V, G) := ContinuousMap.fst.comp ContinuousMap.snd
    let w : C(G × G × V, V) := ContinuousMap.snd.comp ContinuousMap.snd
    exact (Y p (a * b) w (g, h, v)).symm.trans
      ((DFunLike.congr_fun (p.mul_act _ a b w) (g, h, v)).trans
      ((Y p a _ (g, h, v)).trans
        (congrArg (fun t => (p.act (G × V) ContinuousMap.fst ContinuousMap.snd) (a (g, h, v), t))
          (Y p b w (g, h, v)))))
  have Ψadd : ∀ (p : OMA.S_mo_303127.PointsRep K G V) (g : G) (v w : V),
      (p.act (G × V) ContinuousMap.fst ContinuousMap.snd) (g, v + w) =
        (p.act (G × V) ContinuousMap.fst ContinuousMap.snd) (g, v) +
          (p.act (G × V) ContinuousMap.fst ContinuousMap.snd) (g, w) := by
    intro p g v w
    let a : C(G × V × V, G) := ContinuousMap.fst
    let w₁ : C(G × V × V, V) := ContinuousMap.fst.comp ContinuousMap.snd
    let w₂ : C(G × V × V, V) := ContinuousMap.snd.comp ContinuousMap.snd
    exact (Y p a (w₁ + w₂) (g, v, w)).symm.trans
      ((DFunLike.congr_fun (p.add_act _ a w₁ w₂) (g, v, w)).trans
        (congrArg₂ (· + ·) (Y p a w₁ (g, v, w)) (Y p a w₂ (g, v, w))))
  have Ψscalar : ∀ (p : OMA.S_mo_303127.PointsRep K G V) (g : G) (c : K) (v : V),
      (p.act (G × V) ContinuousMap.fst ContinuousMap.snd) (g, c • v) =
        c • (p.act (G × V) ContinuousMap.fst ContinuousMap.snd) (g, v) := by
    intro p g c v
    let a : C(G × K × V, G) := ContinuousMap.fst
    let c' : C(G × K × V, K) := ContinuousMap.fst.comp ContinuousMap.snd
    let w : C(G × K × V, V) := ContinuousMap.snd.comp ContinuousMap.snd
    exact (Y p a (OMA.S_mo_303127.scale K V c' w) (g, c, v)).symm.trans
      ((DFunLike.congr_fun (p.scalar_act _ a c' w) (g, c, v)).trans
        (congrArg (fun t => c • t) (Y p a w (g, c, v))))
  have ext1 : ∀ r r' : OMA.S_mo_303127.ClassicalRep K G V, r.act = r'.act → r = r' := by
    rintro ⟨a, _, _, _, _⟩ ⟨a', _, _, _, _⟩ h
    obtain rfl : a = a' := h
    rfl
  have ext2 : ∀ p p' : OMA.S_mo_303127.PointsRep K G V,
      (∀ {X} [TopologicalSpace X] (g : C(X, G)) (v : C(X, V)), p.act X g v = p'.act X g v) →
        p = p' := by
    rintro ⟨a, _, _, _, _, _⟩ ⟨a', _, _, _, _, _⟩ h
    obtain rfl : a = a' := by
      funext X inst g v
      exact @h X inst g v
    rfl
  refine ⟨⟨fun r => ⟨fun X _ g v => ⟨fun x => r.act (g x, v x),
      r.act.continuous.comp (g.continuous.prodMk v.continuous)⟩,
      fun _ _ _ => ContinuousMap.ext fun _ => rfl,
      fun _ _ v => ContinuousMap.ext fun x => r.unit_act (v x),
      fun _ _ g h v => ContinuousMap.ext fun x => r.mul_act (g x) (h x) (v x),
      fun _ _ g v w => ContinuousMap.ext fun x => r.add_act (g x) (v x) (w x),
      fun _ _ g c v => ContinuousMap.ext fun x => r.scalar_act (g x) (c x) (v x)⟩,
    fun p => ⟨p.act (G × V) ContinuousMap.fst ContinuousMap.snd, Ψunit p, Ψmul p, Ψadd p,
      Ψscalar p⟩,
    fun r => ext1 _ _ (ContinuousMap.ext fun _ => rfl),
    fun p => ext2 _ _ fun g v => ContinuousMap.ext fun x => (Y p g v x).symm⟩,
    fun _ _ _ _ _ _ => rfl⟩
