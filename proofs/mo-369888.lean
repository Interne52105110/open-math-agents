import OMAStatements.S_mo_369888
import Mathlib

/-!
Use the ideal of germs vanishing near the origin at zero and the whole
analytic ring elsewhere. A local basis would need positive rank at zero,
but uniqueness forces zero rank at every nearby nonzero point.
-/

open Filter Topology OMA.S_mo_369888 in
theorem OMA.solution : type_of% @OMA.S_mo_369888.main := by
  let J : DifferentialIdeal :=
    { mem := fun x f => AnalyticAt ℂ f x ∧ (x = 0 → f =ᶠ[𝓝 x] fun _ => 0)
      analytic := fun h => h.1
      congr := fun h e => ⟨h.1.congr e, fun hx => e.symm.trans (h.2 hx)⟩
      local_mem := by
        intro x f h
        by_cases hx : x = 0
        · filter_upwards [h.1.eventually_analyticAt] with y hy
          exact ⟨hy, fun e => by rw [show y = x from e.trans hx.symm]; exact h.2 hx⟩
        · filter_upwards [h.1.eventually_analyticAt, (isClosed_singleton.isOpen_compl.mem_nhds (show x ∈ ({0} : Set ℂ)ᶜ from hx))] with y hy hn
          exact ⟨hy, fun e => ((show y ≠ 0 from hn) e).elim⟩
      zero_mem := fun _ => ⟨analyticAt_const, fun _ => Filter.EventuallyEq.rfl⟩
      sub_mem := by
        intro x f g h k
        refine ⟨h.1.sub k.1, fun e => ?_⟩
        filter_upwards [h.2 e, k.2 e] with z hz gz
        exact (sub_eq_zero.mpr (hz.trans gz.symm))
      mul_mem := by
        intro x f g h k
        refine ⟨h.mul k.1, fun e => ?_⟩
        filter_upwards [k.2 e] with z hz
        exact mul_eq_zero_of_right _ hz
      deriv_mem := by
        intro x f h
        refine ⟨h.1.deriv, fun e => ?_⟩
        simpa using (h.2 e).deriv }
  refine ⟨J, ?_⟩
  intro free
  obtain ⟨U,ho,h0,n,b,hb,h⟩ := free 0
  cases n with
  | zero =>
    obtain ⟨c,_,hc,_⟩ := h 0 h0 (fun _ => 1) analyticAt_const
    have bad := (hc.2 rfl).self_of_nhds
    simp at bad
  | succ n =>
    have near : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ∈ U :=
      nhdsWithin_le_nhds (ho.mem_nhds h0)
    have ne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), z ≠ 0 := self_mem_nhdsWithin
    obtain ⟨y,hy,hn⟩ := (near.and ne).exists
    obtain ⟨c,_,_,hu⟩ := h y hy (fun _ => 0) analyticAt_const
    have eq (a : ℂ) : c 0 y = a := by
      let d := fun (i : Fin (n+1)) (_ : ℂ) => if i = 0 then a else 0
      have hh : J.mem y (fun z => 0 - ∑ i, d i z * b i z) := by
        refine ⟨?_, fun e => (hn e).elim⟩
        simp only [d, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        exact analyticAt_const.sub (analyticAt_const.mul (hb 0 y hy))
      simpa [d] using (hu d (fun _ => analyticAt_const) hh 0).self_of_nhds
    exact zero_ne_one ((eq 0).symm.trans (eq 1))
