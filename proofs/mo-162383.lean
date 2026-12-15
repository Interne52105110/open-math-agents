import OMAStatements.S_mo_162383
import Mathlib

/-!
Use the bar differential twice and subtract a lifted coboundary. The carry identity follows from division with remainder, and the diagonal test telescopes around the cycle.
-/

open OMA.S_mo_162383 in
theorem OMA.solution : type_of% @OMA.S_mo_162383.main := by
  have neg {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : AbHom A B) (x : A) :
      f.toFun (-x) = -f.toFun x := by
    apply eq_neg_of_add_eq_zero_left
    rw [← f.map_add, neg_add_cancel, f.map_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G A B _ _ _ f
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro b w x y z
      simp only [d3,d2,mul_assoc]
      abel
    · intro u
      exact ⟨fun _ _ => 0, by simp [d2]⟩
    · rintro u v ⟨b,h⟩
      refine ⟨fun x y => -b x y, fun x y z => ?_⟩
      have e := h x y z
      simp only [d2] at e ⊢
      rw [show v x y z + -u x y z = -(u x y z + -v x y z) by abel,e]
      abel
    · rintro u v w ⟨a,h⟩ ⟨b,k⟩
      refine ⟨fun x y => a x y + b x y, fun x y z => ?_⟩
      rw [show u x y z + -w x y z = (u x y z + -v x y z) + (v x y z + -w x y z) by abel,
        h,k]
      simp only [d2]
      abel
    · intro u h w x y z
      simpa only [d3,f.map_add,neg,f.map_zero] using congrArg f.toFun (h w x y z)
    · rintro u ⟨b,h⟩
      refine ⟨fun x y => f.toFun (b x y), fun x y z => ?_⟩
      simp only [← h,d2,f.map_add,neg]
  · intro G E Q _ _ _ f s hs
    constructor
    · intro u h w x y z
      simp only [d3,f.map_add,neg,hs]
      exact h w x y z
    · intro b
      refine ⟨fun x y z => s (d2 b x y z) - d2 (fun i j => s (b i j)) x y z, ?_, ?_⟩
      · intro x y z
        simp only [d2,sub_eq_add_neg,f.map_add,neg,hs,add_neg_cancel]
      · intro w x y z
        simp only [d3,d2,mul_assoc]
        abel
  · refine ⟨?_, by decide, by decide, ?_⟩
    · intro x y u v
      apply Fin.ext
      simp only [mvMap]
      omega
    · intro A _ m hm
      have sm (n : ℕ) (a : A) : OMA.S_mo_162383.nsmulRec n a = n • a := by
        induction n with
        | zero => simp [OMA.S_mo_162383.nsmulRec]
        | succ n ih => rw [OMA.S_mo_162383.nsmulRec,ih,succ_nsmul]
      constructor
      · intro a ha
        rw [sm] at ha
        refine ⟨fun i => i.val • a, zero_smul _ _, ?_, fun _ => one_smul _ _⟩
        intro x y
        change ((x.val + y.val) % m) • a = _
        rw [← add_smul]
        generalize x.val + y.val = n
        have e := congrArg (fun k : ℕ => k • a) (Nat.mod_add_div n m)
        simpa [add_smul,mul_comm m,mul_smul,ha] using e
      · intro f hz hf h1
        have e (n : ℕ) : f ⟨n % m,Nat.mod_lt _ hm⟩ = n • f ⟨1,h1⟩ := by
          induction n with
          | zero => simpa using hz
          | succ n ih =>
            rw [succ_nsmul, ← ih, ← hf]
            apply congrArg f
            exact Fin.ext (Nat.mod_add_mod n m 1).symm
        rw [sm,← e]
        simpa using hz
  · have rem (m : ℕ) (hm : 0 < m) (x y : Fin m) :
        ((addMod m hm x y).val : ℤ) + (m : ℤ) * carryBit m x y = x.val + (y.val : ℤ) := by
      unfold carryBit addMod
      exact_mod_cast Nat.mod_add_div (x.val + y.val) m
    have tel (m : ℕ) (hm : 2 ≤ m) (b : Fin m → Fin m → ℤ) :
        ∃ f : ℕ → ℤ, f m = f 0 ∧ ∀ k (hk : k < m),
          d2Cyc m (by omega) b ⟨1,by omega⟩ ⟨k,hk⟩ ⟨1,by omega⟩ = f k - f (k+1) := by
      let i : Fin m := ⟨1,hm⟩
      let j (k : ℕ) : Fin m := ⟨k%m,Nat.mod_lt _ (by omega)⟩
      refine ⟨fun k => b (j k) i - b i (j k), by simp [j], ?_⟩
      intro k hk
      have e : j k = ⟨k,hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
      have a : addMod m (by omega) i ⟨k,hk⟩ = j (k+1) := by
        apply Fin.ext
        simp [addMod,i,j,add_comm]
      change b ⟨k,hk⟩ i - b (addMod m (by omega) i ⟨k,hk⟩) i + b i (j (k+1)) - b i ⟨k,hk⟩ =
        (b (j k) i - b i (j k)) - (b (j (k+1)) i - b i (j (k+1)))
      rw [e,a]
      ring
    have test (m : ℕ) (hm : 2 ≤ m) (r : ℤ) (hr : 1 ≤ r) (lt : r < m)
        (b : Fin m → Fin m → ℤ) (h : ∀ x y z, (r * cyclicCocycle m x y z -
          d2Cyc m (by omega) b x y z) % (m : ℤ) = 0) : False := by
      obtain ⟨f,hf,he⟩ := tel m hm b
      let j (k : ℕ) : ℤ := ((k % m : ℕ) : ℤ)
      have aux (n : ℕ) (hn : n ≤ m) :
          (m : ℤ)^2 ∣ r * (n - j n) - m * (f 0 - f n) := by
        induction n with
        | zero => simp [j]
        | succ n ih =>
          have hn' : n < m := hn
          have e := h ⟨1,hm⟩ ⟨n,hn'⟩ ⟨1,hm⟩
          rw [he,cyclicCocycle] at e
          obtain ⟨u,hu⟩ := Int.dvd_of_emod_eq_zero e
          obtain ⟨v,hv⟩ := ih (by omega)
          have t := rem m (by omega) ⟨n,hn'⟩ ⟨1,hm⟩
          change j (n+1) + _ = (n : ℤ) + ((1 : ℕ) : ℤ) at t
          have jn : j n = n := by simp only [j,Nat.mod_eq_of_lt hn']
          rw [jn] at hv
          change r * (((1 : ℕ) : ℤ) * _) - _ = _ at hu
          simp only [Nat.cast_succ] at hu t ⊢
          refine ⟨u+v, ?_⟩
          linear_combination (m : ℤ) * hu + hv - r * t
      obtain ⟨v,hv⟩ := aux m le_rfl
      simp [j, hf] at hv
      have eq : r = m * v := by
        apply mul_right_cancel₀ (by omega : (m : ℤ) ≠ 0)
        linear_combination hv
      have d : (m : ℤ) ∣ r := ⟨v,eq⟩
      exact (not_le.mpr lt) (Int.le_of_dvd (by omega) d)
    refine ⟨?_, ?_, fun m hm r hr lt ⟨b,h⟩ => test m hm r hr lt b h,
      fun r hr lt ⟨b,h⟩ => test 12 (by decide) r hr lt b h⟩
    · intro m hm w x y z
      have e : addMod m hm (addMod m hm x y) z = addMod m hm x (addMod m hm y z) := by
        apply Fin.ext
        simp [addMod,Nat.add_assoc]
      have c : carryBit m x y + carryBit m (addMod m hm x y) z =
          carryBit m y z + carryBit m x (addMod m hm y z) := by
        apply mul_left_cancel₀ (by omega : (m : ℤ) ≠ 0)
        have t := rem m hm (addMod m hm x y) z
        rw [e] at t
        linear_combination rem m hm x y + t - rem m hm y z - rem m hm x (addMod m hm y z)
      apply Int.emod_eq_zero_of_dvd
      refine ⟨carryBit m w x * carryBit m y z, ?_⟩
      simp only [d3Cyc, cyclicCocycle]
      linear_combination (w.val : ℤ) * c - carryBit m y z * rem m hm w x
    · intro m hm b
      obtain ⟨f,hf,he⟩ := tel m hm b
      suffices ∀ n ≤ m, intSum (fun k => if hk : k < m then
          d2Cyc m (by omega) b ⟨1,by omega⟩ ⟨k,hk⟩ ⟨1,by omega⟩ else 0) n = f 0 - f n by
        rw [this m le_rfl,hf,sub_self]
      intro n hn
      induction n with
      | zero => simp [intSum]
      | succ n ih =>
        rw [intSum,ih (by omega),dif_pos (show n < m from hn),he]
        ring
