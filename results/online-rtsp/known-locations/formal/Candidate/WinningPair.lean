import Candidate.DyadicScan
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}

variable {g : Graph V}

def menu (d : Space V) (pool : List V) (se : List (Ball V)) (J : Nat) :=
  (List.range (J-76)).flatMap (sheet d pool se)

def winner (d : Space V) (pool : List V) (se : List (Ball V)) (g : Graph V) (J : Nat) :=
  least (fee d pool se g) (start V,start V) (menu d pool se J)

theorem at_choice (d : Space V) (e : Basis pool se) (loc : Local pool g) {J : Nat}
    (enough : 77 ≤ J) :
    winner d pool se g J ∈ menu d pool se J := by
  obtain ⟨q,m,_⟩ := sheet_offer e loc d 0
  have p : q ∈ menu d pool se J := List.mem_flatMap.mpr ⟨0,List.mem_range.mpr (by omega),m⟩
  apply least_mem
  cases w : menu d pool se J with
  | nil => rw [w] at p;contradiction
  | cons => rfl

theorem select_info (d : Space V) (e : Basis pool se) (loc : Local pool g) {J : Nat}
    (enough : 77 ≤ J) :
    let q := winner d pool se g J
    Station d se q.1 ∧ Station d se q.2 ∧ Later se q.1 q.2 ∧ ratio*q.1.time ≤ q.2.time ∧
    6 ≤ q.2.time ∧ q.2.time ≤ scale J := by
  have m := at_choice d e loc enough
  obtain ⟨j,z,p⟩ := List.mem_flatMap.mp m
  have k := List.mem_range.mp z
  have ⟨h,t,r,v,f,a⟩ := sheet_info e (s:=(winner d pool se g J).1)
    (t:=(winner d pool se g J).2) p
  exact ⟨h,t,r,v,f,Rat.le_trans a (scale_le (by omega))⟩

theorem price_bands (d : Space V) (e : Basis pool se) (loc : Local pool g) {J N : Nat}
    (enough : 77*N ≤ J) :
    (N:Rat)*fee d pool se g (winner d pool se g J) ≤
      phi d se g (atBand d pool se (77*N))-phi d se g (atBand d pool se 0) := by
  induction N with
  | zero => simp only [Nat.mul_zero,Rat.natCast_ofNat,Rat.zero_mul,Rat.sub_self];exact Rat.le_refl
  | succ k ih =>
    rw [Nat.mul_succ] at enough ⊢
    have u := ih (by omega)
    obtain ⟨p,m,v⟩ := sheet_offer e loc d (77*k)
    have hit : p ∈ menu d pool se J :=
      List.mem_flatMap.mpr ⟨77*k,List.mem_range.mpr (by omega),m⟩
    have low : fee d pool se g (winner d pool se g J) ≤ fee d pool se g p := least_le _ _ hit
    rw [Rat.natCast_add,Rat.natCast_ofNat,Rat.add_mul,Rat.one_mul];grind

theorem price_total (d : Space V) (e : Basis pool se) (loc : Local pool g) {J N : Nat}
    (enough : 77*N ≤ J) :
    (N:Rat)*fee d pool se g (winner d pool se g J) ≤ 9*sumOn g (fare d) := by
  have h := price_bands d e loc enough
  have := (phi_range d se g (atBand d pool se (77*N))).2
  have := (phi_range d se g (atBand d pool se 0)).1
  grind

def layers : Nat := 10^24
def epochs : Nat := 10^22
def tau : Rat := 1/10^20
def tiny : Rat := 1/10^110
def sparseFactor (J : Nat) := (10:Rat)^116*scale J

theorem calibration (f h C : Rat) (fee : (epochs:Rat)*f ≤ 9*h) (bound : h ≤ 2*C)
    (pos : 0 ≤ C) : f ≤ tau*C := by
  have q : 0 < (epochs:Rat) := by decide +kernel
  have r : 18 ≤ (epochs:Rat)*tau := by decide +kernel
  have u := Rat.mul_le_mul_of_nonneg_right r pos
  apply Rat.le_of_mul_le_mul_left _ q
  rw [←Rat.mul_assoc]
  grind

theorem tiny_width (m C t : Rat) (J : Nat) (size : sparseFactor J*m ≤ 4*C)
    (delay : t ≤ scale J) (mass : 0 ≤ m) (base : 0 ≤ C) : (2*t-1)*m ≤ tiny*C := by
  have k := Rat.mul_le_mul_of_nonneg_right delay mass
  let D : Rat := 10^116
  have q : 0<D := by unfold D;decide +kernel
  have v : 8 ≤ D*tiny := by unfold D;decide +kernel
  have z := Rat.mul_le_mul_of_nonneg_right v base
  have e := Rat.mul_le_mul_of_nonneg_left
    (show (2*t-1)*m ≤ 2*(scale J*m) by grind) (Rat.le_of_lt q)
  change (D * scale J) * m ≤ _ at size
  apply Rat.le_of_mul_le_mul_left _ q
  grind

theorem large_ratio : 0 < 2/(ratio-1) ∧ 2/(ratio-1) ≤ tau := by decide +kernel

end OnlineRTSP.Geo
