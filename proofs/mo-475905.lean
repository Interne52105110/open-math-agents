import OMAStatements.S_mo_475905
import Mathlib

/-!
Zero germs restrict and glue by transitivity. For strictness remove the earlier
points from a neighborhood supporting a nonzero germ at the next point.
-/

open OMA.S_mo_475905 in
theorem OMA.solution : type_of% @OMA.S_mo_475905.main := by
  intro T A x hx hn
  have l (u v) : Sub T (T.meet u v) u := fun y h => ((T.mem_meet u v y).mp h).1
  have r (u v) : Sub T (T.meet u v) v := fun y h => ((T.mem_meet u v y).mp h).2
  have down {u v} (h : Sub T v u) (s : A.M u) (y) (hy : T.mem v y)
      (hs : ZeroGerm A u s y) : ZeroGerm A v (A.res h s) y := by
    obtain ⟨w,k,hw,e⟩ := hs
    have m : Sub T (T.meet v w) u := fun z hz => h z (l v w z hz)
    refine ⟨_, l v w, (T.mem_meet _ _ _).mpr ⟨hy,hw⟩, ?_⟩
    rw [A.trans h _ m, ← A.trans k (r v w) m, e, A.res_zero]
  have up {u v} (h : Sub T v u) (s : A.M u) (y)
      (hs : ZeroGerm A v (A.res h s) y) : ZeroGerm A u s y := by
    obtain ⟨w,k,hw,e⟩ := hs
    have m : Sub T w u := fun z hz => h z (k z hz)
    exact ⟨_,m,hw,(A.trans h k m s).symm.trans e⟩
  let F : Nat → Subsheaf A := fun n => {
    has := fun u s => ∀ i, i < n → T.mem u (x i) → ZeroGerm A u s (x i)
    zero := fun u _ _ h => ⟨u,fun _ e => e,h,A.res_zero _⟩
    sub := by
      intro u s t hs ht i hi h
      obtain ⟨v,k,hv,e⟩ := hs i hi h
      obtain ⟨w,j,hw,d⟩ := ht i hi h
      have m : Sub T (T.meet v w) u := fun z hz => k z (l v w z hz)
      refine ⟨_,m,(T.mem_meet _ _ _).mpr ⟨hv,hw⟩,?_⟩
      rw [A.res_sub, ← A.trans k (l v w) m s, ← A.trans j (r v w) m t,
        e,d,A.res_zero,A.res_zero,A.sub_zero]
    act := by
      intro u d s hs i hi h
      obtain ⟨v,k,hv,e⟩ := hs i hi h
      exact ⟨_,k,hv,by rw [A.res_act,e,A.act_zero]⟩
    restrict := fun _ _ h s hs i hi e => down h s _ e (hs i hi (h _ e))
    glue := by
      intro u s hs i hi h
      obtain ⟨v,k,hv,e⟩ := hs _ h
      exact up k s _ (e i hi hv) }
  refine ⟨F,fun _ _ _ => Iff.rfl,?_⟩
  intro n
  refine ⟨fun _ _ h i hi => h i (by omega),?_⟩
  obtain ⟨u,hu,s,hs⟩ := hn n
  have cut (k : Nat) (hk : k ≤ n) : ∃ v, ∃ _ : Sub T v u,
      T.mem v (x n) ∧ ∀ i, i < k → ¬ T.mem v (x i) := by
    induction k with
    | zero => exact ⟨u,fun _ e => e,hu,fun _ hi => by omega⟩
    | succ k ih =>
      obtain ⟨v,j,hv,hj⟩ := ih (by omega)
      refine ⟨T.meet v (T.withoutPoint (x k)),fun z hz => j z (l _ _ z hz),
        (T.mem_meet _ _ _).mpr ⟨hv,(T.mem_withoutPoint _ _).mpr
          (fun e => by have := hx _ _ e; omega)⟩,?_⟩
      intro i hi he
      rcases (T.mem_meet _ _ _).mp he with ⟨a,b⟩
      by_cases e : i = k
      · exact (T.mem_withoutPoint _ _).mp b (congrArg x e)
      exact hj i (by omega) a
  obtain ⟨v,j,hv,hj⟩ := cut n le_rfl
  exact ⟨v,A.res j s,fun i hi h => (hj i hi h).elim,
    fun h => hs (up j s _ (h n (by omega) hv))⟩
