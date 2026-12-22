import RP.SF167.SyncSolve
import RP.SF167.Wire
namespace Tempo
open QCode Finset R67
theorem width_count (n : ℕ) :
    ((List.range n).toFinset.filter (fun j => 2^j < n)).card = widthOf n := by
  suffices h : (List.range n).toFinset.filter (fun j => 2^j < n)=Finset.range (widthOf n) from
    by rw [h,Finset.card_range]
  ext j
  rw [mem_filter,List.mem_toFinset,List.mem_range,Finset.mem_range,
    ← not_le (a:=widthOf n),width_iff,not_le]
  exact and_iff_right_of_imp fun h => (Nat.lt_two_pow_self).trans h


theorem code_width (m : Scale) (n k : ℕ) (e : k<2^n) : room m k≤n+4 := by
  have ht := log_le e.le
  change m.size [↑k] ≤ _
  rw [Scale.more,Scale.empty]
  cases m <;> simp [Scale.volume]
  omega


namespace Source
open R67.Input R67.Wire

theorem little {n v : ℕ} (h : v<2^n) : Bin.decode (binary n v)=v := by
  induction n generalizing v with
  | zero =>
    rw [pow_zero] at h
    obtain rfl : v=0 := by omega
    rfl
  | succ n ih =>
    have hv := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (show v < 2^n * 2 by rw [← pow_succ];exact h)
    rw [binary]
    change Nat.bit (decide (v%2=1)) (Bin.decode (binary n (v/2)))=_
    rw [ih hv]
    have := Nat.mod_add_div v 2
    rcases Nat.mod_two_eq_zero_or_one v with e|e
    · rw [e,show decide (0=1)=false by decide,Nat.bit_false];dsimp only;omega
    rw [e,decide_eq_true rfl,Nat.bit_true];dsimp only;omega

theorem roundTrip (l : List Bool) : binary l.length (Bin.decode l)=l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change binary (l.length+1) (Nat.bit a (Bin.decode l))=_
    rw [binary,Nat.bit_mod_two,Nat.bit_div_two,ih]
    cases a <;> rfl

def allSeeds (n : ℕ) : Fin (2^n) ≃ {l : List Bool // l.length=n} where
  toFun i := ⟨binary n i.val, binary_size ..⟩
  invFun l := ⟨Bin.decode l, (Bin.rank_iff ..).mp ((Bin.fitDigits _).trans_eq l.property)⟩
  left_inv i := Fin.ext (little i.isLt)
  right_inv l := by
    apply Subtype.ext
    change binary n (Bin.decode l.val)=l.val
    exact (congrArg (fun x => binary x (Bin.decode l.val)) l.property.symm).trans (roundTrip _)

end Source
end Tempo

namespace Tempo.Coupon
open R67 Finset
variable {E D : Type}
def number (M : Market E D) (j : ℕ) : Fin (2^bits M.count) :=
  ⟨j % M.singles.size,Nat.mod_lt _ M.singles.size_pos⟩
def choice (M : Market E D) (j : ℕ) := M.singles.draw (number M j)
end Tempo.Coupon

namespace Tempo.Coin
open Finset R67 R67.Orders Function
noncomputable section
variable {E V D : Type} [DecidableEq E] {g : Net V E D} {P F : Finset E}


theorem image {X Y : Type} (l : Lottery X) (f : X → Y) (j : ℕ) :
    (l.image f).readWord j=f (l.readWord j) := by
  induction l generalizing j with
  | leaf => rfl
  | roll t w ih =>
    rw [Lottery.image,Lottery.readWord,Lottery.readWord]
    exact ih _ _

abbrev State (E : Type) := Finset E × ℕ × Bool
def get (w : Menu E) (j : ℕ) := w.draw ⟨j % w.size,Nat.mod_lt _ w.size_pos⟩

def roll (w : Menu E) (P : Finset E) (j : ℕ) : State E :=
  match get w j with
  | none => (P ∪ w.stop,j,false)
  | some i => (P ∪ w.purchase i,j/w.size,true)

def step (k : R67.Program E) (s : State E) :=
  if s.2.2 then roll (k.book s.1) s.1 s.2.1 else s

def finish (k : R67.Program E) (s : State E) :=
  if s.2.2 then s.1 ∪ (k.book s.1).stop else s.1

theorem advance (k : R67.Program E) (n j : ℕ) (P : Finset E) :
    (k.random (n+1) P).readWord j =
      match get (k.book P) j with
      | none => (k.book P).stop
      | some i => k.pay P i ∪ (k.random n (k.nextSet P i)).readWord (j/(k.book P).size) := by
  rw [R67.Program.random,Lottery.readWord]
  unfold get Menu.size
  cases he : (k.book P).draw ⟨j % 2^bits (k.book P).count,Nat.mod_lt _ (k.book P).size_pos⟩ with
  | none => rfl
  | some i => exact image _ _ _

theorem trajectory (k : R67.Program E) (n j : ℕ) (P : Finset E) :
    finish k ((step k)^[n] (P,j,true))=P ∪ (k.random n P).readWord j := by
  induction n generalizing P j with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply,advance]
    change finish k ((step k)^[n] (roll (k.book P) P j))=_
    rw [roll]
    cases he : get (k.book P) j with
    | none =>
      have hs : step k (P ∪ (k.book P).stop,j,false)=(P ∪ (k.book P).stop,j,false) := rfl
      dsimp only
      rw [iterate_fixed hs];rfl
    | some i =>
      dsimp only
      rw [ih,union_assoc]

theorem remains (k : R67.Program E) (s : State E) (n : ℕ) :
    ((step k)^[n] s).2.1 ≤ s.2.1 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply',step]
    split
    · rw [roll]
      split
      · exact ih
      exact (Nat.div_le_self _ _).trans ih
    exact ih

end
end Tempo.Coin


/-! Tokens -/
namespace Tempo.Joint
open R67 Finset QCode
variable {I : Type} {A : I → Type} [∀ i,QCode (A i)] {m : I → Scale} {x : I → Word}
    {a : ∀ i,A i} {n k : I → ℕ}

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

theorem Meter.need (hn : Meter m x n) : Meter m x (fun i => R67.need (n i)) := by
  have h := ((Meter.fixed m x 4000000).mul hn).mul ((Meter.fixed m x 1).add hn)
  have hq := ((Ready.fixed m x (4000000:ℚ)).mul hn.ready.coe).mul
    ((Ready.fixed m x (1:ℚ)).add ((Ready.fixed m x R67.p).mul hn.ready.coe))
  have ht := h.list.toSet.keep
    (fun i j => (j:ℚ)<4000000*(n i:ℚ)*(1+p*n i)) (fun r _ ha _ => ha.coe.ratLt (hq.via r))
  apply ht.amount.change
  intro i
  have he : R67.need (n i)≤4000000*n i*(1+n i) := by
    apply Nat.ceil_le.mpr
    push_cast
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) Auction.p_le)
  have hw : ((List.range (4000000*n i*(1+n i))).toFinset.filter
      (fun j : ℕ => (j:ℚ)<4000000*(n i:ℚ)*(1+p*n i)))=Finset.range (R67.need (n i)) := by
    ext j
    rw [mem_filter,List.mem_toFinset,List.mem_range,mem_range,←Nat.lt_ceil]
    exact and_iff_right_of_imp fun hj => lt_of_lt_of_le hj he
  rw [hw,card_range]

theorem Meter.bag (hn : Meter m x n) :
    Meter m x (fun i => (2:ℕ)^bits (n i)) :=
  ((Meter.fixed _ _ 1).add ((Meter.fixed _ _ 2).mul hn.need)).smaller
    hn.need.width.two (fun _ => tickets_polynomial _)
end Tempo.Joint

/-! Coupon -/
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Pack R67.Orders R67.Net
variable {M : ∀ i,Market (E i) (D i)}
    {σ η : ∀ i,Mask (D i)} {b₀ : ∀ i,Bid (E i) (D i)}
    {u v : ∀ i,Fin (M i).count} {t : I → Slot}
    {z : ∀ i,Pack.Table (Fin (M i).count)} {c : I → ℚ}
variable {seed : I → ℕ} {id : ∀ i,Fin (2^R67.bits (M i).count)}
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.marketValue (hm : Ready m x M) :
    Ready m x (fun i => (M i).singles.norm) :=
  (Ready.fixed m x (1:ℚ)).add ((Ready.fixed _ _ R67.p).mul
    (hm.papers.ids.setSum _ fun r v hv _ => hm.massAt r v hv))
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.quota (hm : Ready m x M) (hu : Ready m x u) :
    Ready m x (fun i => (M i).singles.exactTickets (u i)) :=
  ((hm.papers.bag.ready.coe.mul (Ready.fixed _ _ R67.p)).mul
    (hm.massAt.atValue hu)).div hm.marketValue
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.coupons (hm : Ready m x M) (hu : Ready m x u) :
    Meter m x (fun i => (M i).singles.tickets (u i)) := by
  have he (i) : (M i).singles.tickets (u i) ≤ (M i).singles.size := by
    let hp := (M i).singles
    have ht : hp.tickets (u i) ≤ hp.used :=
      single_le_sum (f:=hp.tickets) (fun _ _ => Nat.zero_le _) (mem_univ _)
    exact ht.trans hp.used_le
  exact hm.papers.bag.smaller ((hm.papers.bag.integerBelow (hm.quota hu)).change
    fun i => integer_eq (he i) ((M i).singles.rounds (u i))) he
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.stubs (hm : Ready m x M) :
    Ready m x (fun i => (M i).singles.pool) := by
  have hv : Ready m x (fun i => List.ofFn (fun j : Fin (M i).count => j)) :=
    hm.papers.positions.change fun _ => (List.ofFn_id _).symm
  exact hv.concatMap _ fun r _ he _ => ((hm.via r).coupons he).replicate he.some
omit [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (E i)] in
theorem Ready.menuDraw (hm : Ready m x M) (hj : Ready m x id) :
    Ready m x (fun i => (M i).singles.draw (id i)) :=
  ((hm.stubs.getOpt hj.value).fromOption (Ready.none ..)).change
    fun i => (interval_spec (M i).singles.tickets
      (List.ofFn (fun j : Fin (M i).count => j)) (id i).val).symm
end Tempo.Joint

/-! Seed -/
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Pack R67.Orders R67.Net
variable {M : ∀ i,Market (E i) (D i)}
    {σ η : ∀ i,Mask (D i)} {b₀ : ∀ i,Bid (E i) (D i)}
    {u v : ∀ i,Fin (M i).count} {t : I → Slot}
    {z : ∀ i,Pack.Table (Fin (M i).count)} {c : I → ℚ}
omit [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (E i)] [(i : I) → DecidableEq (D i)] in
theorem Given.seedCount (hg : Given m x g) :
    Meter m x (fun i => Solver.seedLength (V i) (E i)) := by
  have he := hg.edges.totalCount
  have h₁ := he.mul hg.points.totalCount
  have h₂ := h₁.mul ((((Meter.fixed m x 2).mul h₁).add (Meter.fixed m x 1)).mul
    (Meter.fixed m x R67.Auction.budget))
  exact he.mul h₂.need.width
end Tempo.Joint

/-! FairBits -/
namespace Tempo.Joint
open QCode R67

theorem Ready.readBits {I : Type} {x : I → Word} {m : I → Scale} {l : I → List Bool}
    (hl : Ready m x l) : Ready m x (fun i => Bin.decode (l i)) := by
  have ht : Tame m x (fun _ => 0) l (fun _ => Nat.bit) := by
    apply Tame.within (hl.lengthBound.add (Small.const _ 4))
    intro i t he
    exact (code_width _ t.length (Bin.decode t)
      ((Bin.rank_iff ..).mp (Bin.fitDigits t))).trans (Nat.add_le_add_right he.length_le 4)
  apply hl.induct (Ready.fixed m x 0) ht
  intro J j y r a b ha hb _
  have hd := (Ready.fixed (m ∘ j) y (2:ℕ)).mulNat hb
  exact (ha.flag.ite (hd.addNat (Ready.fixed (m ∘ j) y 1)) hd).change
    fun i => by cases a i <;> rfl
namespace Source
open Tempo.Source R67.Input R67.Wire
end Source
end Tempo.Joint
