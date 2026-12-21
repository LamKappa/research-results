import Word3.StreamSetup

/-!
Input memory for the full dense computation. Only d, e and the two compact
slabs have nonzero initialization. All headers, powers and transpose
dimensions are produced by the actual program.
-/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I m : Store} {l i j a b c o R d Y Z e N t h u v A B X V w : ℕ}
    {x : Index i d → Vec Y e} {y : Index j d → Vec Y e}

def rawInput (R Z : ℕ) (x : Index i d → Vec Y e) (y : Index j d → Vec Y e) : Store :=
  let left := workEnd 97 R d Z e
  let right := left + i^d*Y^e
  let stop := right + j^d*Y^e
  fun k =>
    if k = 0 then (d : ℤ)
    else if k = 1 then (e : ℤ)
    else if left ≤ k ∧ k < right then slabWord (numbered x) (k-left)
    else if right ≤ k ∧ k < stop then slabWord (numbered y) (k-right)
    else 0

theorem raw_left (R Z : ℕ) (x : Index i d → Vec Y e) (y : Index j d → Vec Y e) :
    Slab (rawInput R Z x y) (workEnd 97 R d Z e) (numbered x) := by
  intro f k
  have hh := block_lt f.isLt (offset_lt k)
  have hlo : 97 ≤ workEnd 97 R d Z e := Nat.le_add_right _ _
  simp only [rawInput]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
    Nat.add_assoc, Nat.add_sub_cancel_left]
  exact slabWord_at _ _ _

theorem raw_right (R Z : ℕ) (x : Index i d → Vec Y e) (y : Index j d → Vec Y e) :
    Slab (rawInput R Z x y) (workEnd 97 R d Z e + i^d*Y^e) (numbered y) := by
  intro f k
  have hh := block_lt f.isLt (offset_lt k)
  have hlo : 97 ≤ workEnd 97 R d Z e := Nat.le_add_right _ _
  simp only [rawInput]
  rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_left (by omega),Nat.add_assoc _ _ (offset k), Nat.add_sub_cancel_left]
  exact slabWord_at _ _ _

theorem raw_fits (hR : 1 < R) (hZ : 1 < Z)
    (hspace : pipelineSpace i j a b c o R d Y Z e ≤ w)
    (hX : ∀ k, Bounded (x k) X) (hV : ∀ k, Bounded (y k) V)
    (hx : X ≤ w) (hy : V ≤ w) :
    Fits w (rawInput R Z x y) := by
  intro k
  have hd := fit_depth hR d
  have he := fit_depth hZ e
  unfold pipelineSpace at hspace
  simp only [rawInput]
  split_ifs
  · rw [Int.natAbs_natCast]; omega
  · rw [Int.natAbs_natCast]; omega
  · exact (slabWord_bound (x := numbered x) (fun i => hX (unrank i)) _).trans hx
  · exact (slabWord_bound (x := numbered y) (fun i => hV (unrank i)) _).trans hy
  · exact Nat.zero_le _

theorem raw_outside (a b c o R Z : ℕ) (x : Index i d → Vec Y e) (y : Index j d → Vec Y e)
    (k : ℕ) (hk : pipelineSpace i j a b c o R d Y Z e ≤ k) : rawInput R Z x y k = 0 := by
  have h₁ : workEnd 97 R d Z e+i^d*Y^e+j^d*Y^e ≤ k := by
    unfold workEnd
    unfold pipelineSpace at hk
    rw [Nat.mul_add (Y^e), Nat.mul_add (Y^e), Nat.mul_comm (Y^e) (i^d),
      Nat.mul_comm (Y^e) (j^d)] at hk
    omega
  have h₂ : 97 ≤ workEnd 97 R d Z e := Nat.le_add_right _ _
  simp only [rawInput]
  split_ifs <;> first | exact rfl | omega

def programFactor (a b c R Z : ℕ) := fullFactor a b c R Z + Meta.price Meta.fields + 1200

theorem Pipeline.budget_bound (T : Pipeline i j a b c o R Y Z)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hR : 1 < R) (hZ : 1 < Z)
    (hi : 0 < i) (hj : 0 < j) (ho : 0 < o) (d e : ℕ) :
    T.budget d e ≤ programFactor a b c R Z * ((d+e+1)*(Z^e*R^d)) := by
  have hfit := T.finished_bound ha hb hc hR hZ hi hj ho d e
  have hpos : 1 ≤ Z^e*R^d := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hle : d+e+1 ≤ (d+e+1)*(Z^e*R^d) := by
    simpa using Nat.mul_le_mul_left (d+e+1) hpos
  have hlarge : Meta.price Meta.fields ≤ Meta.price Meta.fields * ((d+e+1)*(Z^e*R^d)) := by
    simpa using Nat.mul_le_mul_left (Meta.price Meta.fields)
      (show 1 ≤ (d+e+1)*(Z^e*R^d) by omega)
  rw [Pipeline.budget, Meta.budget,programFactor,
    Nat.add_mul _ 1200,Nat.add_mul (fullFactor a b c R Z)]
  omega

theorem physical_full (T : Pipeline i j a b c o R Y Z)
    (ha : 1 < a) (hb : 1 < b) (hc : 1 < c) (hR : 1 < R) (hZ : 1 < Z)
    (hi : 0 < i) (hj : 0 < j) (ho : 0 < o) (hY : 0 < Y) (hA : 0 < A) (hB : 0 < B)
    (hN : 2 ≤ N) (hr : R^d ≤ N^t) (hz : Z^e ≤ N^h)
    (hX : ∀ k, Bounded (x k) (N^u)) (hV : ∀ k, Bounded (y k) (N^v))
    (I : Store) (l : ℕ) :
    let P := packedPorts i j a b c o R d Y Z e
    let s := pipelineSpace i j a b c o R d Y Z e
    let w := N^T.wordExp A B t h u v
    let m := rawInput R Z x y
    (T.program A B).size ≤ w ∧ s ≤ w ∧ Fits w m ∧
      ∃ n k, Run I l s w (T.program A B) m n k ∧ Fits w n ∧
        k ≤ programFactor a b c R Z * ((d+e+1)*(Z^e*R^d)) ∧
        Slab n P.result (numbered (T.result A B x y)) ∧
        (∀ l ≥ 97, (workEnd 97 R d Z e ≤ l ∧ l < P.leftTemp) ∨ s ≤ l → n l = m l) := by
  let s := pipelineSpace i j a b c o R d Y Z e
  let w := N^T.wordExp A B t h u v
  let m := rawInput R Z x y
  have hcap := T.word_bounds (A := A) (B := B) (u := u) (v := v) hN hR hr hz (le_refl w)
  obtain ⟨_,hs,_,_,_,_,_,_,_,hu,hv⟩ := hcap
  have hfit : Fits w m := raw_fits hR hZ hs hX hV hu hv
  let dev : Device := ⟨I,l,s,w⟩
  obtain ⟨hcode,n,k,hrun,hfit',hk,hout,hkeep⟩ := ready_run (D := dev) (m := m) T
    ha hb hc hR hZ hi hj ho hY hA hB hN hr hz le_rfl hs (le_refl w)
    (by simp [m,rawInput]) (by simp [m,rawInput]) hfit
    (raw_left _ _ _ _) (raw_right _ _ _ _) hX hV
  exact ⟨hcode,hs,hfit,n,k,hrun,hfit',hk.trans (T.budget_bound ha hb hc hR hZ hi hj ho _ _),
    hout,hkeep⟩

end Word3.Stream
