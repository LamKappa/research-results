import Candidate.ReturnMark
namespace OnlineRTSP.Geo
open Network Listing
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool X : List V} {a b : Ball V} {s t : Stage V} {o x y u : V}
    {K C time : Rat} {p : List (V × Rat)} {r : V → Rat}
variable {whole march targets line path front l : List V}
    {prior tail : List (V × Rat)} {v : V × Rat} {f : V → V}
variable {L S D F B Z A : Rat} {work : Ball V → Rat}

variable {pairs : V → List V} {done : List V} {charge : V → Rat} {J : Nat}
    {g0 : Enclose.Book}

def farMark (d : Space V) (se : List (Ball V)) (t : Stage V)
    (o : V) (r : V→Rat) (A : Rat) (z : V) :=
  A+d.d o (project d se t o z)<r z

structure Samples (d : Space V) (pool : List V) (se : List (Ball V)) (t : Stage V)
    (o : V) (r : V→Rat) (A : Rat) (done : List V) (pairs : V→List V)
    (X : List V) (stamp val : V→Rat) : Prop where
  unique : X.Nodup
  onRoute : X⊆backbone d pool se t o
  ready : ∀ x∈X,A+d.d o x≤stamp x
  cap : ∀ x∈X,val x≤Refill.quote d pool x (collectLeft d se t pairs x) r (stamp x)

variable {stamp val : V→Rat}

theorem Samples.suffix (b : Samples d pool se t o r A done pairs (x::X) stamp val) :
    Samples d pool se t o r A done pairs X stamp val :=
  ⟨(List.nodup_cons.mp b.unique).2,fun _ m => b.onRoute (.tail _ m),
    fun _ m => b.ready _ (.tail _ m),fun _ m => b.cap _ (.tail _ m)⟩

theorem Samples.marked (b : Samples d pool se t o r A done pairs X stamp val)
    (h : Geometry d pool o se s t K) (full : ∀ v,v∈pool) (m : Outstanding d pool se t o done pairs)
    {x : V} (v : x∈X) (pos : 0<val x) :
    ∃ z, farMark d se t o r A z := by
  let item := stationAt d se t done pairs val x
  have good := m.station (charge:=val) h full (b.onRoute v)
  have price : 0<Refill.quote d pool item.1 item.2.1 r (stamp x) := by
    have := b.cap x v
    dsimp only [item,stationAt];grind
  obtain ⟨z,j,u⟩ := positive_quote (a0:=item) good.1 price
  have eq : project d se t o z=x := good.2.all_at (active_customer (a0:=item) j)
  refine ⟨z,?_⟩
  rw [farMark,eq];have := b.ready x v;grind

theorem Samples.invoice_on (b : Samples d pool se t o r A done pairs X stamp val)
    (h : Geometry d pool o se s t K) (full : ∀ v,v∈pool) (m : Outstanding d pool se t o done pairs)
    (last : endpoint x l=o) (hit : ∀ z,farMark d se t o r A z → z∈x::l) :
    sumOn X val ≤ available d pool se s t o x l X := by
  induction X with
  | nil => exact available_zero ..
  | cons y X ih =>
    let item := stationAt d se t done pairs val y
    obtain ⟨st,ok⟩ := m.station (charge:=val) h full (b.onRoute (.head _))
    have all (z : V) (k : localMark r item (stamp y) z) : z∈x::l := by
      apply hit
      have eq : project d se t o z=y := ok.all_at k.1
      rw [farMark,eq];have := b.ready y (.head _);have := k.2;grind
    have upper := ok.charge h st (W:=Refill.quote d pool y (collectLeft d se t pairs y) r (stamp y))
      (T:=stamp y) (.inr rfl) last all (front:=X) (List.nodup_cons.mp b.unique).1
    have cost := b.cap y (.head _)
    have rest := ih b.suffix
    change val y+sumOn X val≤_
    exact Rat.le_trans (Rat.le_trans (Rat.add_le_add_right.mpr cost)
      (Rat.add_le_add_left.mpr rest)) upper

end OnlineRTSP.Geo

