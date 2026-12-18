import RP.Tempo.SolverTime
namespace Tempo
open R85 Finset QCode

theorem exact_floor {q : ℚ} {n : ℕ} (h : (n:ℚ) ≤ q ∧ q < (n:ℚ)+1) :
    (q.floor:ℚ)=(n:ℚ) := by
  have ht : ⌊q⌋=(n:ℤ) := Int.floor_eq_iff.mpr (by simpa only [Int.cast_natCast] using h)
  change (⌊q⌋:ℚ)=(n:ℚ)
  rw [ht,Int.cast_natCast]

theorem divide_nat (a n : ℕ) (h : 0 < n) :
    (((a:ℚ)/n).floor:ℚ)=((a/n:ℕ):ℚ) := by
  apply exact_floor
  have hn : (0:ℚ)<n := by exact_mod_cast h
  rw [le_div_iff₀ hn,div_lt_iff₀ hn]
  constructor
  · exact_mod_cast Nat.div_mul_le_self a n
  exact_mod_cast ((Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self _))

theorem width_count (n : ℕ) :
    ((List.range n).toFinset.filter (fun j => 2^j < n)).card = widthOf n := by
  suffices h : (List.range n).toFinset.filter (fun j => 2^j < n)=Finset.range (widthOf n) from
    by rw [h,Finset.card_range]
  ext j
  rw [mem_filter,List.mem_toFinset,List.mem_range,Finset.mem_range,
    ← not_le (a:=widthOf n),width_iff,not_le]
  exact and_iff_right_of_imp fun h => (Nat.lt_two_pow_self).trans h

variable {I : Type} {A : I → Type} [∀ i,QCode (A i)] {m : Scale} {x : I → Word}
    {a : ∀ i,A i} {n k : I → ℕ}
theorem Ready.divNat (ha : Ready m x n) (hb : Ready m x k) (hk : ∀ i,0<k i) :
    Ready m x (fun i => n i/k i) :=
  Ready.ofNat ((ha.coe.div hb.coe).floor.change fun i => divide_nat _ _ (hk i))

theorem Ready.modNat (ha : Ready m x n) (hb : Ready m x k) (hk : ∀ i,0<k i) :
    Ready m x (fun i => n i%k i) :=
  (ha.subNat (hb.mulNat (ha.divNat hb hk))).change fun _ => Nat.mod_eq_sub_mul_div.symm

theorem Meter.replicate (hn : Meter m x n) (ha : Ready m x a) :
    Ready m x (fun i => List.replicate (n i) (a i)) :=
  (hn.list.map (fun i _ => a i) fun r _ _ _ => ha.via r).change fun i =>
    by rw [List.map_const',List.length_range]

theorem Meter.two (hn : Meter m x n) : Ready m x (fun i => (2:ℕ)^n i) := by
  apply Ready.ofNat
  refine (hn.replicate (Ready.fixed _ _ (2:ℚ))).product.change fun _ => ?_
  rw [List.prod_replicate,Nat.cast_pow,Nat.cast_ofNat]

theorem Meter.width (hn : Meter m x n) : Meter m x (fun i => widthOf (n i)) := by
  have ht := hn.list.toSet.keep (fun i j => 2^j < n i)
    (fun r _ ha he =>
      let h := hn.via r
      let hp := h.smaller ha (fun i => (List.mem_range.mp (List.mem_toFinset.mp (he i))).le)
      (h.ready.natLe hp.two).neg.iff fun _ => not_le)
  exact ht.amount.change fun _ => width_count _

theorem Meter.need (hn : Meter m x n) : Meter m x (fun i => R85.need (n i)) :=
  ((Meter.fixed _ _ 200000).mul hn).add (((Meter.fixed _ _ 101348).mul hn).mul hn)

theorem Meter.bag (hn : Meter m x n) :
    Meter m x (fun i => (2:ℕ)^bits (n i)) :=
  ((Meter.fixed _ _ 1).add ((Meter.fixed _ _ 2).mul hn.need)).smaller
    hn.need.width.two (fun _ => tickets_polynomial _)

end Tempo
