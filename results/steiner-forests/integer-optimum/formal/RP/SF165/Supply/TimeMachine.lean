import RP.SF165.Supply.TimePrice
/-! A price path is replayed by a bounded explicit stack. The MARK job
also stores its promised finite endpoint set. -/

/- TimeInstructions -/
namespace R65.Supply.Road
open Finset
open Tempo (Scale Chart trail trail_length trail_closed views containsView newView through)
open R67 hiding Net Width Pouch center packSize prec Menu Setup Stamp
open R67.Net (peak)
open R67.Parcel (Spec Device device Supplied)
open R67.Parcel.Dispatch (result)
open R65.Supply.Net (allowanceRate)
open R65.Supply.Sale R65.Supply.Sale.Bucket R65.Supply.Sale.Dispatch
variable {V E D T : Type} [Fintype V] [DecidableEq V] [QCode V]
    [Fintype E] [DecidableEq E] [DecidableEq T] [QCode T]
    {g : Net V E D} {f : T → Menu D}
    {X S L : Finset T} {Y U : T → ℚ} {q : V → V → ℚ}
    {C : Dial} {d : Chart} {m : Scale}

noncomputable section
open scoped Classical


variable {bs : Boxes T} {z : Finset T × Finset T}

variable {H : Finset V} {A A' : Sale.Prefix g f H} {s : Stamp T}
    {a b v : V} {n N : ℕ} {l : List (V × V)}


abbrev StartJob (V T : Type) := Boxes T × V × V
abbrev JoinJob (V T : Type) := Stamp T × V × V
abbrev ContinueJob (V T : Type) := Stamp T × V × V × V × ℕ
abbrev Job (V T : Type) :=
  StartJob V T ⊕ JoinJob V T ⊕ ContinueJob V T ⊕ (Finset T × Finset V)

def send (bs : Boxes T) (a b : V) : Job V T := .inl (bs,a,b)
def link (s : Stamp T) (x : V × V) : Job V T := .inr (.inl (s,x))
def resume (s : Stamp T) (a b v : V) (n : ℕ) : Job V T := .inr (.inr (.inl (s,a,b,v,n)))
def mark (V : Type) (Z : Finset T) (H : Finset V) : Job V T := .inr (.inr (.inr (Z,H)))

def strip (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial) (s : Stamp T) :=
  primitive g f Y C s.1.1 s.1.2 (quotes g f Y U C s.2)
def drive (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial) (s : Stamp T) :=
  device (strip g f Y U C s) U (allowanceRate Y)
def track (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (s : Stamp T) (a b : V) :=
  result (drive g f Y U C s) (Bucket.window C) (2*s.1.2.card+1) a b

def legs (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (s : Stamp T) (j : Spec V T) :=
  (pointer g f (quotes g f Y U C s.2) (top C Y s.1.1) (Dispatch.radius C Y s.1.2)
    (lengthBound C) j.1 j.2.1 j.2.2.1 j.2.2.2).2
def promises (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (s : Stamp T) (j : Spec V T) :=
  (pointer g f (quotes g f Y U C s.2) (top C Y s.1.1) (Dispatch.radius C Y s.1.2)
    (lengthBound C) j.1 j.2.1 j.2.2.1 j.2.2.2).1.1

def unpack (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (s : Stamp T) (j : Spec V T) : List (Job V T) :=
  (legs g f Y U C s j).map (link s) ++ [mark V j.2.2.1 (promises g f Y U C s j)]

theorem track_bound (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (s : Stamp T) (a b : V) :
    (track g f Y U C s a b).length ≤ 2*s.1.2.card+1 := Tempo.Road.route_size ..

omit [QCode V] [DecidableEq E] in
theorem script_bound {u : R67.Net.Band.Desk.Plan V} {X : Finset V}
    (h : u ∈ R67.Net.Band.Desk.scripts g univ q n X) : u.2.length ≤ n := by
  induction n generalizing X u with
  | zero => rw [R67.Net.Band.Desk.scripts,mem_singleton] at h;rw [h];rfl
  | succ n ih =>
    rw [R67.Net.Band.Desk.scripts,mem_insert,mem_biUnion] at h
    rcases h with rfl|⟨x,_,h⟩
    · exact Nat.zero_le _
    split at h
    next =>
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact Nat.succ_le_succ (ih hy)
    contradiction

theorem legs_bound (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (s : Stamp T) (j : Spec V T) :
    (legs g f Y U C s j).length ≤ lengthBound C := by
  unfold legs pointer
  generalize h : List.head? _ = o
  cases o with
  | none => exact Nat.zero_le _
  | some d =>
    have hh := (mem_filter.mp (mem_serial.mp (List.mem_of_mem_head? h))).1
    exact script_bound hh

theorem visible_keys {j : ↥(strip g f Y U C s)} :
    j.val.2.2.1 ⊆ s.1.2 :=
  (in_pieces.mp j.property).1
end
end R65.Supply.Road

/- TimeDispatchStep -/
namespace R65.Supply.Road
open Finset
open Tempo (Scale Chart trail trail_length trail_closed views containsView newView through)
open R67 hiding Net Width Pouch center packSize prec Menu Setup Stamp
open R67.Net (peak)
open R67.Parcel (Spec Device device Supplied)
open R67.Parcel.Dispatch (result)
open R65.Supply.Net (allowanceRate)
open R65.Supply.Sale R65.Supply.Sale.Bucket R65.Supply.Sale.Dispatch
variable {V E D T : Type} [Fintype V] [DecidableEq V] [QCode V]
    [Fintype E] [DecidableEq E] [DecidableEq T] [QCode T]
    {g : Net V E D} {f : T → Menu D}
    {X S L : Finset T} {Y U : T → ℚ} {q : V → V → ℚ}
    {C : Dial} {d : Chart} {m : Scale}

noncomputable section
open scoped Classical


variable {bs : Boxes T} {z : Finset T × Finset T}

variable {H : Finset V} {A A' : Sale.Prefix g f H} {s : Stamp T}
    {a b v : V} {n N : ℕ} {l : List (V × V)}


abbrev Frame (g : Net V E D) (f : T → Menu D) (H : Finset V) :=
  Sale.Prefix g f H × List (Job V T)

section
variable (Y U : T → ℚ) (C : Dial) (A : Sale.Prefix g f H)

def openGate (s : Stamp T) (a b : V) : Frame g f H :=
  let l := track g f Y U C s a b
  if Dispatch.bill A a b ≤ (drive g f Y U C s).fee l + 4*Dispatch.radius C Y s.1.2 then
    (Dispatch.pay A a b,[])
  else (A,[resume s a b a l.length])

def startOne (bs : Boxes T) (a b : V) : Frame g f H :=
  match bs with
  | [] => (Dispatch.pay A a b,[])
  | z::r => openGate Y U C A (z,r) a b

def attachOne (s : Stamp T) (a b : V) : Frame g f H :=
  if Dispatch.bill A a b ≤ jointPrice g (quotes g f Y U C s.2) (top C Y s.1.1) a b then
    (Dispatch.pay A a b,[])
  else (A,[send s.2 a b])

def onItem (s : Stamp T) (a b x : V)
    (j : ↥(strip g f Y U C s)) (l : List ↥(strip g f Y U C s)) : Frame g f H :=
  let d := drive g f Y U C s
  match (shortcuts d U (Dispatch.radius C Y s.1.2) A x (j::l)).head? with
  | some ((_,i,r),v) => (via A x v (d.dst i),[resume s a b (d.dst i) r.length])
  | none => (A,unpack g f Y U C s j.val ++ [resume s a b (d.dst j) l.length])

def followOne (s : Stamp T) (a b x : V) (l : List ↥(strip g f Y U C s)) : Frame g f H :=
  match l with
  | [] => (A,[])
  | j::r => onItem Y U C A s a b x j r

def returnTo (s : Stamp T) (a b x : V) (n : ℕ) : Frame g f H :=
  let l := track g f Y U C s a b
  followOne Y U C A s a b x (l.drop (l.length - n))

def push : Job V T → Frame g f H
  | .inl (r,x,y) => startOne Y U C A r x y
  | .inr (.inl (s,x,y)) => attachOne Y U C A s x y
  | .inr (.inr (.inl (s,x,y,v,n))) => returnTo Y U C A s x y v n
  | .inr (.inr (.inr M)) => (claim A M.1 M.2,[])

def extend (F : Frame g f H) (l : List (Job V T)) : Frame g f H := (F.1,F.2++l)

def next (p : Frame g f H) : Frame g f H :=
  match p.2 with
  | [] => p
  | a::l => extend (push Y U C p.1 a) l
end

theorem same_tail {α : Type} {l l' : List α} (e : l <:+ l') :
    l'.drop (l'.length-l.length)=l := by
  obtain ⟨w,rfl⟩ := e
  simp
theorem return_eq {l : List ↥(strip g f Y U C s)}
    (e : l <:+ track g f Y U C s a b) :
    returnTo Y U C A s a b v l.length=followOne Y U C A s a b v l := by
  dsimp only [returnTo]
  rw [same_tail e]

end
end R65.Supply.Road

/- TimeSends -/
namespace R65.Supply.Road
open Finset
open Tempo (Scale Chart trail trail_length trail_closed views containsView newView through)
open R67 hiding Net Width Pouch center packSize prec Menu Setup Stamp
open R67.Net (peak)
open R67.Parcel (Spec Device device Supplied)
open R67.Parcel.Dispatch (result)
open R65.Supply.Net (allowanceRate)
open R65.Supply.Sale R65.Supply.Sale.Bucket R65.Supply.Sale.Dispatch
variable {V E D T : Type} [Fintype V] [DecidableEq V] [QCode V]
    [Fintype E] [DecidableEq E] [DecidableEq T] [QCode T]
    {g : Net V E D} {f : T → Menu D}
    {X S L : Finset T} {Y U : T → ℚ} {q : V → V → ℚ}
    {C : Dial} {d : Chart} {m : Scale}

noncomputable section
open scoped Classical


variable {bs : Boxes T} {z : Finset T × Finset T}

variable {H : Finset V} {A A' : Sale.Prefix g f H} {s : Stamp T}
    {a b v : V} {n N : ℕ} {l : List (V × V)}

variable {A'' : Sale.Prefix g f H} {i : Job V T} {t r : List (Job V T)} {k h : ℕ}
open Function

def Runs (Y U : T → ℚ) (C : Dial) (A : Sale.Prefix g f H)
    (t : List (Job V T)) (B : Sale.Prefix g f H) (k : ℕ) : Prop :=
  ∀ r, ∃ h ≤ k,(next Y U C)^[h] (A,t++r)=(B,r)

namespace Runs
theorem more (e : Runs Y U C A t A' k) (hk : k≤h) : Runs Y U C A t A' h := by
  intro r
  obtain ⟨n,hn,he⟩ := e r
  exact ⟨n,hn.trans hk,he⟩

theorem skip (Y U : T → ℚ) (C : Dial) (A : Sale.Prefix g f H) :
    Runs Y U C A [] A 0 := fun _ => ⟨0,le_rfl,rfl⟩

theorem chain (e : Runs Y U C A t A' k) (d : Runs Y U C A' r A'' h) :
    Runs Y U C A (t++r) A'' (k+h) := by
  intro o
  obtain ⟨a,ha,he⟩ := e (r++o)
  obtain ⟨b,hb,hj⟩ := d o
  refine ⟨a+b,Nat.add_le_add ha hb,?_⟩
  rw [List.append_assoc,Nat.add_comm,iterate_add_apply,he,hj]

theorem single (he : push Y U C A i=(A',t)) (e : Runs Y U C A' t A'' k) :
    Runs Y U C A [i] A'' (k+1) := by
  intro r
  obtain ⟨a,ha,hb⟩ := e r
  refine ⟨a+1,Nat.succ_le_succ ha,?_⟩
  rw [iterate_succ_apply]
  change (next Y U C)^[a] (extend (push Y U C A i) r)=_
  rw [he]
  exact hb

theorem done (he : push Y U C A i=(A',[])) : Runs Y U C A [i] A' 1 :=
  single he (skip Y U C A')

theorem finish (e : Runs Y U C A t A' k) (hk : k≤n) :
    (next Y U C)^[n] (A,t)=(A',[]) := by
  obtain ⟨h,hh,he⟩ := e []
  rw [List.append_nil] at he
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (hh.trans hk)
  rw [Nat.add_comm,iterate_add_apply,he]
  exact iterate_fixed (f:=next Y U C) rfl _

end Runs

def fuelCost (C : Dial) (n : ℕ) := n*(lengthBound C+2)+1
def clock (C : Dial) (N : ℕ) := fuelCost C (2*N+1)+1

theorem positive (C : Dial) (N : ℕ) : 1 ≤ clock C N := Nat.le_add_left ..

def runner (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial) (bs : Boxes T) :=
  (layers g f Y U C bs).dispatch

def mainJob (Y U : T → ℚ) (C : Dial) (bs : Boxes T) (x y : V)
    (A : Sale.Prefix g f H) := runner g f Y U C bs x y H A

def Executes (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (bs : Boxes T) (N : ℕ) :=
  ∀ {H} (x y : V) (A : Sale.Prefix g f H), let e := mainJob Y U C bs x y A
    Runs Y U C A [send bs x y] e.out (e.ticks*clock C N)

theorem start_here (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial) (N : ℕ) :
    Executes g f Y U C [] N := by
  intro H x y A
  change Runs Y U C A [send [] x y] (Dispatch.pay A x y) (1*clock C N)
  rw [one_mul]
  exact (Runs.done rfl).more (positive ..)
end
end R65.Supply.Road

/- TimeLay -/
namespace R65.Supply.Road
open Finset
open Tempo (Scale Chart trail trail_length trail_closed views containsView newView through)
open R67 hiding Net Width Pouch center packSize prec Menu Setup Stamp
open R67.Net (peak)
open R67.Parcel (Spec Device device Supplied)
open R67.Parcel.Dispatch (result)
open R65.Supply.Net (allowanceRate)
open R65.Supply.Sale R65.Supply.Sale.Bucket R65.Supply.Sale.Dispatch
variable {V E D T : Type} [Fintype V] [DecidableEq V] [QCode V]
    [Fintype E] [DecidableEq E] [DecidableEq T] [QCode T]
    {g : Net V E D} {f : T → Menu D}
    {X S L : Finset T} {Y U : T → ℚ} {q : V → V → ℚ}
    {C : Dial} {d : Chart} {m : Scale}

noncomputable section
open scoped Classical


variable {bs : Boxes T} {z : Finset T × Finset T}

variable {H : Finset V} {A A' : Sale.Prefix g f H} {s : Stamp T}
    {a b v : V} {n N : ℕ} {l : List (V × V)}

variable {A'' : Sale.Prefix g f H} {i : Job V T} {t r : List (Job V T)} {k h : ℕ}
open Function


def legFn (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial) (s : Stamp T) :=
  joint (quotes g f Y U C s.2) (top C Y s.1.1) (runner g f Y U C s.2)

def redeem (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (s : Stamp T) (j : Spec V T) : Action g f :=
  fulfill (quotes g f Y U C s.2) (top C Y s.1.1) (Dispatch.radius C Y s.1.2)
    (lengthBound C) (runner g f Y U C s.2) j.1 j.2.1 j.2.2.1 j.2.2.2

theorem Executes.join (h : Executes g f Y U C s.2 N) (a b : V)
    (A : Sale.Prefix g f H) :
    let e := legFn g f Y U C s a b H A
    Runs Y U C A [link s (a,b)] e.out (e.ticks*clock C N+1) := by
  dsimp only [legFn,joint]
  split
  next e =>
    have hm : push Y U C A (link s (a,b))=(Dispatch.pay A a b,[]) := by
      simp only [push,link,attachOne,ite_eq_left e]
    exact (Runs.done hm).more (Nat.le_add_left ..)
  next e =>
    have hm : push Y U C A (link s (a,b))=(A,[send s.2 a b]) := by
      simp only [push,link,attachOne,ite_eq_right e]
    exact Runs.single hm (h a b A)

theorem Executes.panel (h : Executes g f Y U C s.2 N) (l : List (V × V))
    (A : Sale.Prefix g f H) :
    let e := Dispatch.panel (legFn g f Y U C s) l H A
    Runs Y U C A (l.map (link s)) e.out (e.ticks*clock C N+l.length) := by
  induction l generalizing A with
  | nil =>
    dsimp only [Dispatch.panel,List.map_nil,List.length_nil]
    rw [Nat.zero_mul]
    exact Runs.skip Y U C A
  | cons a l ih =>
    obtain ⟨a,b⟩ := a
    have he := h.join (s:=s) a b A
    have hd := ih (legFn g f Y U C s a b H A).out
    dsimp only [Dispatch.panel,List.map_cons,List.length_cons]
    rw [Nat.add_mul]
    exact (he.chain hd).more (by omega)

theorem Executes.redeem (h : Executes g f Y U C s.2 N) (j : Spec V T)
    (A : Sale.Prefix g f H) :
    let e := Road.redeem g f Y U C s j H A
    Runs Y U C A (unpack g f Y U C s j) e.out (e.ticks*clock C N+lengthBound C+1) := by
  let l := legs g f Y U C s j
  let e := Dispatch.panel (legFn g f Y U C s) l H A
  have he := h.panel (s:=s) l A
  have hc : Runs Y U C e.out [mark V j.2.2.1 (promises g f Y U C s j)] (claim e.out j.2.2.1 (promises g f Y U C s j)) 1 := Runs.done rfl
  exact (he.chain hc).more (Nat.add_le_add_right
    (Nat.add_le_add_left (legs_bound g f Y U C s j) _) _)

theorem ticket_eq (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (w : Marker V T) :
    ticket g f Y U C w =
      loadOut (redeem g f Y U C w.1 w.2 {w.2.1} (beginAt g f {w.2.1})) := by
  dsimp only [ticket]
  rw [fees_layers]; rfl

end
end R65.Supply.Road

/- TimeResume -/
namespace R65.Supply.Road
open Finset
open Tempo (Scale Chart trail trail_length trail_closed views containsView newView through)
open R67 hiding Net Width Pouch center packSize prec Menu Setup Stamp
open R67.Net (peak)
open R67.Parcel (Spec Device device Supplied)
open R67.Parcel.Dispatch (result)
open R65.Supply.Net (allowanceRate)
open R65.Supply.Sale R65.Supply.Sale.Bucket R65.Supply.Sale.Dispatch
variable {V E D T : Type} [Fintype V] [DecidableEq V] [QCode V]
    [Fintype E] [DecidableEq E] [DecidableEq T] [QCode T]
    {g : Net V E D} {f : T → Menu D}
    {X S L : Finset T} {Y U : T → ℚ} {q : V → V → ℚ}
    {C : Dial} {d : Chart} {m : Scale}

noncomputable section
open scoped Classical


variable {bs : Boxes T} {z : Finset T × Finset T}

variable {H : Finset V} {A A' : Sale.Prefix g f H} {s : Stamp T}
    {a b v : V} {n N : ℕ} {l : List (V × V)}

variable {A'' : Sale.Prefix g f H} {i : Job V T} {t r : List (Job V T)} {k h : ℕ}
open Function


def fillItem (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (s : Stamp T) (j : ↥(strip g f Y U C s)) := redeem g f Y U C s j.val

def ride (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial) (s : Stamp T) :=
  unfoldRoute (drive g f Y U C s) U (Dispatch.radius C Y s.1.2) (fillItem g f Y U C s)

theorem step_cost (C : Dial) (k n m : ℕ) :
    n+(lengthBound C)+1+(m+fuelCost C k)+1 ≤ n+m+fuelCost C (k+1) := by
  unfold fuelCost
  rw [Nat.succ_mul];omega

set_option maxHeartbeats 1500000 in
theorem Executes.ride (h : Executes g f Y U C s.2 N) (a b : V)
    (v : V) (A : Sale.Prefix g f H) (k : ℕ)
    (l : List ↥(strip g f Y U C s)) (he : l <:+ track g f Y U C s a b)
    (hl : l.length ≤ k) :
    let e := Road.ride g f Y U C s k v l H A
    Runs Y U C A [resume s a b v l.length] e.out (e.ticks*clock C N+fuelCost C k) := by
  induction k generalizing A v l with
  | zero =>
    have hz := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)
    subst l
    have hm : push Y U C A (resume s a b v 0)=(A,[]) :=
      return_eq (A:=A) (v:=v) he
    exact (Runs.done hm).more (by unfold fuelCost;omega)
  | succ k ih =>
    cases l with
    | nil =>
      have hm : push Y U C A (resume s a b v 0)=(A,[]) :=
        return_eq (A:=A) (v:=v) he
      exact (Runs.done hm).more (by unfold fuelCost;omega)
    | cons j l =>
      have hp : push Y U C A (resume s a b v (j::l).length)=onItem Y U C A s a b v j l :=
        return_eq (A:=A) (v:=v) he
      let d := drive g f Y U C s
      have h0 : l.length ≤ k := Nat.le_of_succ_le_succ hl
      dsimp only [Road.ride,unfoldRoute,attempt]
      cases hs : (shortcuts (drive g f Y U C s) U (Dispatch.radius C Y s.1.2) A v (j::l)).head? with
      | none =>
        have hm : push Y U C A (resume s a b v (j::l).length)=
            (A,unpack g f Y U C s j.val ++ [resume s a b (d.dst j) l.length]) := by
          rw [hp]; dsimp only [onItem]; rw [hs]
        let r := fillItem g f Y U C s j H A
        have had := h.redeem (s:=s) j.val A
        have hre := ih (d.dst j) r.out l (List.IsSuffix.trans (List.suffix_cons _ _) he) h0
        refine (Runs.single hm (had.chain hre)).more ?_
        dsimp only
        rw [Nat.add_mul]
        exact step_cost ..
      | some w =>
        obtain ⟨⟨o,i,t⟩,u⟩ := w
        have hw := (in_shortcuts.mp (List.mem_of_mem_head? hs)).1
        have hu : t <:+ j::l := ⟨o++[i],by rw [hw,List.append_assoc,List.singleton_append]⟩
        have ht : t.length ≤ k := by
          have hv := congrArg List.length hw
          simp only [List.length_cons,List.length_append] at hv
          omega
        have hm : push Y U C A (resume s a b v (j::l).length)=
            (via A v u (d.dst i),[resume s a b (d.dst i) t.length]) := by
          rw [hp]; dsimp only [onItem]; rw [hs]
        have hre := ih (d.dst i) (via A v u (d.dst i)) t (hu.trans he) ht
        refine (Runs.single hm hre).more ?_
        dsimp only
        rw [Nat.zero_add]
        exact Nat.add_le_add_left (by unfold fuelCost;rw [Nat.succ_mul];omega) _ |>.trans'
          (Nat.add_assoc ..).le
end
end R65.Supply.Road

/- TimeTranscript -/
namespace R65.Supply.Road
open Finset
open Tempo (Scale Chart trail trail_length trail_closed views containsView newView through)
open R67 hiding Net Width Pouch center packSize prec Menu Setup Stamp
open R67.Net (peak)
open R67.Parcel (Spec Device device Supplied)
open R67.Parcel.Dispatch (result)
open R65.Supply.Net (allowanceRate)
open R65.Supply.Sale R65.Supply.Sale.Bucket R65.Supply.Sale.Dispatch
variable {V E D T : Type} [Fintype V] [DecidableEq V] [QCode V]
    [Fintype E] [DecidableEq E] [DecidableEq T] [QCode T]
    {g : Net V E D} {f : T → Menu D}
    {X S L : Finset T} {Y U : T → ℚ} {q : V → V → ℚ}
    {C : Dial} {d : Chart} {m : Scale}

noncomputable section
open scoped Classical


variable {bs : Boxes T} {z : Finset T × Finset T}

variable {H : Finset V} {A A' : Sale.Prefix g f H} {s : Stamp T}
    {a b v : V} {n N : ℕ} {l : List (V × V)}

variable {A'' : Sale.Prefix g f H} {i : Job V T} {t r : List (Job V T)} {k h : ℕ}
open Function


theorem send_eq (Y U : T → ℚ) (C : Dial) (s : Stamp T) (a b : V)
    (A : Sale.Prefix g f H) :
    mainJob Y U C (s.1::s.2) a b A =
      guard a b ((drive g f Y U C s).fee (track g f Y U C s a b) + 4*Dispatch.radius C Y s.1.2)
      (ride g f Y U C s (2*s.1.2.card+1) a (track g f Y U C s a b)) H A := by
  change routeUp s.1.1 s.1.2 (layers g f Y U C s.2).cost Y U C
    (runner g f Y U C s.2) a b H A=_
  rw [fees_layers,routeUp,higher,routeBy,R67.Net.Band.Desk.square_eq (by simp)]
  rfl

theorem Runs.within (h : Runs Y U C A t A' (n*clock C N+fuelCost C k+1))
    (hk : k ≤ 2*N+1) : Runs Y U C A t A' ((n+1)*clock C N) := by
  apply h.more
  rw [Nat.succ_mul,Nat.add_assoc]
  exact Nat.add_le_add_left
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _) _) _

theorem Executes.cons (h : Executes g f Y U C bs N) (hz : z.2.card ≤ N) :
    Executes g f Y U C (z::bs) N := by
  intro H x y A
  dsimp only
  rw [send_eq Y U C (z,bs),Dispatch.guard]
  split
  next he =>
    have hm : push Y U C A (send (z::bs) x y)=(Dispatch.pay A x y,[]) := by
      change openGate Y U C A (z,bs) x y=_
      dsimp only [openGate];rw [ite_eq_left he]
    change Runs _ _ _ _ _ _ (1*clock C N)
    rw [one_mul]
    exact (Runs.done hm).more (positive ..)
  next he =>
    let s : Stamp T := (z,bs)
    let l := track g f Y U C s x y
    have hm : push Y U C A (send (z::bs) x y)=(A,[resume s x y x l.length]) := by
      change openGate Y U C A (z,bs) x y=_
      dsimp only [openGate];rw [ite_eq_right he]
    have hu := h.ride (s:=s) x y x A _ l ⟨[],rfl⟩ (track_bound ..)
    exact (Runs.single hm hu).within
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hz) 1)

theorem executes (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (he : Inside X bs) :
    Executes g f Y U C bs X.card := by
  induction bs with
  | nil => exact start_here _ _ _ _ _ _
  | cons z bs ih =>
    exact Executes.cons (ih he.shift) (card_le_card (he z List.mem_cons_self).2)
end
end R65.Supply.Road
