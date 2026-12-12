import OMAStatements.S_mo_398023
import Mathlib

/-!
Propagate vanishing up the pages and use the graded equivalences
to identify consecutive filtration terms. At either edge the surviving
graded piece then identifies with the entire module.
-/

theorem OMA.solution : type_of% @OMA.S_mo_398023.main := by
  intro R _ E _ _ L _ _ d sub inf H _ _ F topF botF anti gr
  have vanish (p q : ℕ) (e : Subsingleton (E 2 p q)) (r : ℕ) (hr : 2 ≤ r) :
      Subsingleton (E r p q) := by
    induction r, hr using Nat.le_induction with
    | base => exact e
    | succ r _ ih => exact sub r p q ih
  have step (n p q : ℕ) (hp : p+q=n) (e : Subsingleton (E 2 p q)) :
      F n p = F n (p+1) := by
    refine le_antisymm (fun x hx => ?_) (anti n p)
    let y : F n p := ⟨x, hx⟩
    have eq := (gr n p q hp).injective ((inf p q e).elim
      (gr n p q hp (Submodule.Quotient.mk y)) (gr n p q hp 0))
    have mem := (Submodule.Quotient.mk_eq_zero _).mp eq
    exact mem
  constructor
  · intro h
    constructor
    · intro r hr p q hq
      apply LinearMap.ext
      intro x
      exact (vanish (p+r) (q+1-r) (h _ _ (by omega)) r hr).elim _ _
    intro n
    have down (k : ℕ) (hk : k ≤ n) : F n (n+1-k) = ⊥ := by
      induction k with
      | zero => exact botF n
      | succ k ih =>
        rw [step n (n+1-(k+1)) k (by omega) (h _ _ (by omega)),
          show n+1-(k+1)+1 = n+1-k by omega]
        exact ih (by omega)
    have bot : F n 1 = ⊥ := by simpa using down n le_rfl
    refine ⟨bot, ?_⟩
    let lift : H n → F n 0 := fun x => ⟨x, by rw [topF]; exact Submodule.mem_top⟩
    change Function.Bijective (fun x => gr n 0 n (Nat.zero_add n) (Submodule.Quotient.mk (lift x)))
    constructor
    · intro x y e
      have he := (gr n 0 n (Nat.zero_add n)).injective e
      have hm := (Submodule.Quotient.eq _).mp he
      change x - y ∈ F n 1 at hm
      rw [bot, Submodule.mem_bot] at hm
      exact sub_eq_zero.mp hm
    · intro z
      obtain ⟨v, rfl⟩ := (gr n 0 n (Nat.zero_add n)).surjective z
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      exact ⟨x.val, rfl⟩
  · intro h
    constructor
    · intro r hr p q hq
      apply LinearMap.ext
      intro x
      have es := vanish p q (h _ _ (by omega)) r hr
      rw [es.elim x 0, map_zero, LinearMap.zero_apply]
    intro n
    have up (p : ℕ) (hp : p ≤ n) : F n p = ⊤ := by
      induction p with
      | zero => exact topF n
      | succ p ih =>
        rw [← step n p (n-p) (by omega) (h _ _ (by omega))]
        exact ih (by omega)
    have full := up n le_rfl
    refine ⟨full, ?_⟩
    intro e he
    have sur : Function.Surjective e := by
      intro x
      let y : F n n := ⟨x, by rw [full]; exact Submodule.mem_top⟩
      exact ⟨_, he y⟩
    refine ⟨⟨?_, sur⟩, ?_⟩
    · intro x y eq
      obtain ⟨u, rfl⟩ := (gr n n 0 (Nat.add_zero n)).surjective x
      obtain ⟨v, rfl⟩ := (gr n n 0 (Nat.add_zero n)).surjective y
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ u
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ v
      rw [he, he] at eq
      rw [show a = b from Subtype.ext eq]
    · intro ψ hψ
      apply LinearMap.ext
      intro x
      obtain ⟨y, rfl⟩ := sur x
      exact congrArg e (DFunLike.congr_fun hψ y)
