import Candidate.LayerSamples
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}

variable {g : Graph V}

def scale (j : Nat) : Rat := 2^j

theorem scale_succ (j : Nat) : scale (j+1)=2*scale j := by
  rw [scale,scale,Rat.pow_succ,Rat.mul_comm]

theorem scale_ge (j : Nat) : 1 ≤ scale j := by
  induction j with
  | zero => exact Rat.le_refl
  | succ j ih => rw [scale_succ];grind

theorem scale_next (j : Nat) : scale j < scale (j+1) := by
  rw [scale_succ];have := scale_ge j;grind

theorem scale_le {j k : Nat} (p : j ≤ k) : scale j ≤ scale k := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le p
  clear p
  induction u with
  | zero => exact Rat.le_refl
  | succ u ih => exact Rat.le_trans ih (Rat.le_of_lt (scale_next _))

def atBand (d : Space V) (pool : List V) (se : List (Ball V)) : Nat → Stage V
  | 0 => start V
  | j+1 => reach d pool se (atBand d pool se j) (scale (j+1))

def bandList (d : Space V) (pool : List V) (se : List (Ball V)) (j : Nat) :=
  samples d pool se (atBand d pool se j) (scale (j+1))

structure Station (d : Space V) (se : List (Ball V)) (s : Stage V) : Prop where
  ok : Valid d se s
  birth : Later se (start V) s
  separate : Separate d se s

theorem band_valid (e : Basis pool se) (d : Space V) (j : Nat) :
    let s := atBand d pool se j
    Valid d se s ∧ Later se (start V) s ∧ s.time=scale j := by
  induction j with
  | zero => exact ⟨e.initial _,Later.refl ..,rfl⟩
  | succ j ih =>
    have p := reach_done e ih.1 (endTime:=scale (j+1)) (by rw [ih.2.2];exact scale_le (by omega))
    exact ⟨p.1,ih.2.1.trans p.2.1,p.2.2⟩

theorem band_order (e : Basis pool se) (d : Space V) {j k : Nat} (le : j ≤ k) :
    Later se (atBand d pool se j) (atBand d pool se k) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction m with
  | zero => exact Later.refl ..
  | succ m ih =>
    have p := band_valid e d (j+m)
    exact ih.trans (reach_done e p.1 (endTime:=scale (j+m+1))
      (by rw [p.2.2];exact scale_le (by omega))).2.1

theorem on_band (e : Basis pool se) {j : Nat} (m : s ∈ bandList d pool se j) :
    Station d se s ∧ Later se (atBand d pool se j) s ∧
    Later se s (atBand d pool se (j+1)) ∧ scale j ≤ s.time ∧ s.time < scale (j+1) := by
  have p := band_valid e d j
  have le : (atBand d pool se j).time ≤ scale (j+1) := by rw [p.2.2];exact scale_le (by omega)
  have ⟨ok,sep,b,a,l⟩ := sample_spec e p.1 le m
  exact ⟨⟨ok,p.2.1.trans b,sep⟩,b,a,by rw [←p.2.2];exact b.time,l⟩

def sheet (d : Space V) (pool : List V) (se : List (Ball V)) (j : Nat) :=
  cart (bandList d pool se j) (bandList d pool se (j+76))

def fee (d : Space V) (pool : List V) (se : List (Ball V)) (g : Graph V)
    (q : Stage V × Stage V) :=
  interior d se g q.2-interior d se g q.1+
  charges d pool se g q.1+charges d pool se g q.2

theorem sheet_offer (e : Basis pool se) (loc : Local pool g) (d : Space V) (j : Nat) :
    ∃ q ∈ sheet d pool se j, fee d pool se g q ≤
      phi d se g (atBand d pool se (j+77))-phi d se g (atBand d pool se j) := by
  have point (k : Nat) :
      ∃ t ∈ bandList d pool se k, charges d pool se g t ≤
        4*(bankSum d se g (atBand d pool se (k+1))-bankSum d se g (atBand d pool se k)) := by
    have ok := band_valid e d k
    exact sample_offer e ok.1 loc (endTime:=scale (k+1)) (by rw [ok.2.2,scale_succ])
  obtain ⟨a,x,p⟩ := point j
  obtain ⟨b,y,q⟩ := point (j+76)
  have l := (on_band e x).2.1.interior e d g
  have r := (on_band e y).2.2.1.interior e d g
  have gap := (band_order e d (show j+1 ≤ j+76 by omega)).funds e d g
  refine ⟨(a,b),cart_mem.mpr ⟨x,y⟩,?_⟩
  simp only [fee,phi]
  change interior d se g b ≤ interior d se g (atBand d pool se (j+77)) at r
  change charges d pool se g b ≤ 4*(bankSum d se g (atBand d pool se (j+77))-
      bankSum d se g (atBand d pool se (j+76))) at q
  grind

def ratio : Rat := scale 75
theorem ratio_gt : 1 < ratio := by
  have h := scale_le (show 1≤75 by decide)
  have z : scale 1=2 := by decide +kernel
  unfold ratio;grind

theorem sheet_info (e : Basis pool se) {j : Nat} (pair : (s,t) ∈ sheet d pool se j) :
    Station d se s ∧ Station d se t ∧ Later se s t ∧ ratio*s.time ≤ t.time ∧
    6 ≤ t.time ∧ t.time ≤ scale (j+77) := by
  obtain ⟨left,right⟩ := cart_mem.mp pair
  obtain ⟨sa,_,y,_,x⟩ := on_band e left
  obtain ⟨sb,b,_,low,high⟩ := on_band e right
  have p := (y.trans (band_order e d (show j+1 ≤ j+76 by omega))).trans b
  refine ⟨sa,sb,p,?_,?_,Rat.le_of_lt high⟩
  · have eq : ratio*scale (j+1)=scale (j+76) := by
      unfold scale ratio
      rw [scale,←Polytope.pow_plus,show 75+(j+1)=j+76 by omega]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt x)
      (by have := ratio_gt;grind)) (by rw [eq];exact low)
  · have h := scale_le (show 3 ≤ j+76 by omega)
    exact Rat.le_trans (show 6 ≤ scale 3 by decide +kernel) (Rat.le_trans h low)
end OnlineRTSP.Geo
