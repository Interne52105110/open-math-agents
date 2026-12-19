import OMAStatements.S_mo_112578
import Mathlib

/-!
Compute the operation on doubled classes by induction on bracket sums.
Transfer the boundary condition and extend across the attaching map.
-/

open OMA.S_mo_112578 in
theorem OMA.solution : type_of% @OMA.S_mo_112578.main := by
  intro W S D X P L _ _ _ _ a u v V i j χ cls add z U dbl twice br rel deg inj gen uz dz ua da comm ub bl brt post pre vi chi move glue four degree
  have h (x) : U x = dbl (dbl x) := by
    apply inj
    rw [← comm]
    obtain ⟨l,hl⟩ := gen x
    rw [hl]
    clear hl
    induction l with
    | nil => simp [uz,dz]
    | cons p l ih => rw [List.foldr_cons, ua, ub, bl, brt, da, da, ih]
  obtain ⟨e,he,re⟩ := move (χ.comp V) (a.comp v) (u.comp a)
    (fun s => by simp only [ContinuousMap.comp_apply, vi, chi]) (by rw [pre,post,h])
  obtain ⟨F,hF,hχ⟩ := glue (j.comp u) e he
  have eq : F.comp χ = e := ContinuousMap.ext hχ
  exact ⟨F, (degree F (fun w => ⟨u w,hF w⟩)).trans
    ((congrArg rel eq).trans (re.trans four)),hF⟩
