import Candidate.ListScale
import Candidate.LegHistory
namespace OnlineRTSP.Bit
open Stack hiding Code
open Listing Enclose Deterministic Network
variable {I A B : Type} {N : I → Nat} {s : I → Expr} {f g : I → A} {t : I → Bool}
variable {p h X w x y q R b H r W : I → Rat}

variable {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool left : ∀ i, List (V i)} {o : ∀ i, V i} {d : ∀ i, Network.Space (V i)}
    {π : ∀ i, V i → Rat} {time delay K : I → Rat} {mode : I → Bool}
    {reads : I → Listing.Journal} {z : ∀ i, Refill.Payment (V i)}
    {out : ∀ i, Listing.Output (V i)}
variable {a0 : ∀ i, Listing.Station (V i)} {stops : ∀ i, List (Listing.Station (V i))}
    {x0 y0 : ∀ i, V i} {active : I → Bool} {ep : ∀ i, Refill.Episode (V i)}
    {token : ∀ i, Listing.Trip (V i)} {parts : ∀ i, V i → List (V i)}

theorem record_width {V : Type} [Codec V] {pool : List V} {q0 : Listing.State V}
    (full : ∀ x, x∈pool) {B : Nat} (u : under B q0) :
    width q0≤width pool+32*B+38 := by
  rcases q0 with ⟨p,t,m,R,b,H⟩
  obtain ⟨u1,u2,u3,u4⟩ := u
  dsimp only at u1 u2 u3 u4
  rw [width_pair,width_pair,width_pair,width_pair,width_pair]
  have := width_mem (full p);have := width_bool m
  have := (rwidth t).2;have := (rwidth R).2;have := (rwidth b).2;have := (rwidth H).2
  omega

def allocation (P L D k : Nat) :=
  let unit := P+32*D+38
  unit+((unit+L+1+1)*k+1)+1

theorem record_list {V : Type} [Codec V] {pool : List V} {m : Listing.Record V}
    {l : List (Station V)} {k D : Nat}
    (full : ∀ x, x∈pool) (obs : historyBound D m)
    (sub : ∀ k∈m.2,k.2∈l) (lim : m.2.length≤k) :
    width m≤allocation (width pool) (width l) D k := by
  have one := record_width full obs.1
  have each (z : Leg V) (h : z∈m.2) :
      width z≤width pool+32*D+38+width l+1 := by
    rcases z with ⟨p,a⟩;rw [width_pair]
    have c := record_width full (obs.2 _ h)
    have t := width_mem (sub _ h)
    dsimp only at c t;omega
  have e := width_list each
  have h := Nat.mul_le_mul_left (width pool+32*D+38+width l+1+1) lim
  have eq : width m=width m.1+width m.2+1 := width_pair m.1 m.2
  rw [eq,allocation];omega

theorem allowance_cap (rate : Nat) {h : I → Nat} {k : I → Nat} (m : Bounded N h) (z : Bounded N k)
    (t : Ready N s time) (a : Ready N s b) (c : Ready N s H) :
    Bounded N (fun i => allowance rate (h i) (k i) (time i) (b i) (H i)) := by
  have j := Bounded.const N rate
  have r := a.ratBound.plus (z.times (j.times m))
  have g := (((m.plus r).plus (t.ratBound.plus c.ratBound)).plus (z.times (j.times (m.plus r))))
  apply g.le
  intro i;dsimp only [allowance,coverBalance];omega

theorem allocate_bound {a b c k : I → Nat} (p0 : Bounded N a) (p1 : Bounded N b)
    (q0 : Bounded N c) (l0 : Bounded N k) :
    Bounded N (fun i => allocation (a i) (b i) (c i) (k i)) := by
  have unit := (p0.plus ((Bounded.const N 32).times q0)).plus (Bounded.const N 38)
  have one := Bounded.const N 1
  exact (unit.plus ((((unit.plus p1).plus (Bounded.const N 2)).times l0).plus one)).plus one

end OnlineRTSP.Bit

