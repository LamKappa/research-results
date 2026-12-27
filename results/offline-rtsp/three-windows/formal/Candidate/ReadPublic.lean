import Candidate.BitDecode
namespace OnlineRTSP.Bit
open Stack
variable {k : Nat}

def ask (u : Query k) := u.msg.length
def entry (u : Query k) := bitsTree u.msg
def Seen {A : Type} [Codec A] (f : Query k → A) := Ready ask entry f

def notices (u : Query k) := (List.finRange u.n).map (Released u.raw u.time)
def payload (u : Query k) := packSeed u.seed ++ (putRat u.time ++ ((notices u).flatMap msgBits))

theorem query_data (u : Query k) :
    u.msg=putNat u.n++(tape (knownFields u.data)++payload u) := by
  simp [Query.msg,publicInput,payload,notices,List.flatMap_map,List.append_assoc]

theorem known_len (u : Query k) :
    (knownFields u.data).length=(u.n+1)*(u.n+1)+u.n := by
  simp [knownFields,distances_length]

theorem dim (u : Query k) : u.n ≤ ask u := by
  simp only [ask,query_data,List.length_append,tape_size,known_len]
  omega

theorem read (k : Nat) : Seen (k:=k) Query.msg :=
  Ready.id (a:=Query.msg) ⟨4*Poly.var+1,fun i => (width_bits_nat i.msg).2⟩

theorem header (k : Nat) :
    Seen (fun u : Query k => (u.n,tape (knownFields u.data)++payload u)) :=
  (Ready.takeNat (read k)).same (fun i => by rw [query_data,takeNat_put])

theorem count (k : Nat) : Unary (ask (k:=k)) entry Query.n :=
  (Ready.unary (read k)).recover (Ready.fst (header k)) ((Bounded.base _).le dim)

theorem fields (k : Nat) : Unary (ask (k:=k)) entry (fun u => (knownFields u.data).length) := by
  have one : Unary (ask (k:=k)) entry (fun _ => 1) := Ready.const (read k) [()]
  have e := (count k).plus one
  rw [funext (known_len (k:=k))]
  exact (e.times e).plus (count k)

theorem initialFields (k : Nat) :
    Seen (fun u : Query k => (knownFields u.data,payload u)) :=
  Ready.tape (l:=fun u : Query k => knownFields u.data) (rest:=payload)
    (Ready.snd (header k)) (fields k)

theorem splitSeed (k : Nat) :
    Seen (fun u : Query k => (packSeed u.seed,putRat u.time++(notices u).flatMap msgBits)) := by
  have bits := Ready.snd (initialFields k)
  have top := bits.const k
  apply ((bits.take top).pair (bits.drop top)).same
  intro u
  dsimp only [payload]
  generalize (putRat u.time ++ (notices u).flatMap msgBits) = tail
  have t := List.take_left (l₁:=packSeed u.seed) (l₂:=tail)
  have q := List.drop_left (l₁:=packSeed u.seed) (l₂:=tail)
  rw [packSeed_size] at t q
  rw [t,q]

theorem seedValue (k : Nat) : Seen (fun u : Query k => u.seed.val) :=
  (Ready.fst (splitSeed k)).unLittle.same (fun u => little_correct _ _ u.seed.isLt)

theorem timestamp (k : Nat) :
    Seen (fun u : Query k => (u.time,(notices u).flatMap msgBits)) :=
  (Ready.snd (splitSeed k)).takeRat.same (fun _ => takeRat_put ..)

theorem information (k : Nat) : Seen (notices (k:=k)) := by
  apply Ready.messages (Ready.snd (timestamp k))
  have eq : (fun u : Query k => (notices u).length)=Query.n := by
    funext u;simp [notices]
  rw [eq];exact count k

theorem bell (k : Nat) : Seen (fun u : Query k => alarm u.time) := by
  have t := Ready.fst (timestamp k)
  exact (t.ratAdd t).ratAdd (t.const 1)

def calendar (u : Query k) := dummy u.time (Released u.raw u.time)
def calendarList (u : Query k) := (List.finRange u.n).map (calendar u)

theorem calculate (k : Nat) : Seen (calendarList (k:=k)) := by
  have t := Ready.ratAdd (bell k) (Ready.const (read k) 1)
  have a := Ready.mapWith (information k) (fun u v => v.getD (alarm u.time+1))
    (fun p s => p.fromOpt (t.inMap s))
  exact a.same (fun u => by simp [notices,calendarList,calendar,dummy,Function.comp_def])

theorem readings (k : Nat) :
    Seen (fun u : Query k => (u.n,knownFields u.data,u.seed.val,u.time,notices u,calendarList u)) :=
  (Ready.fst (header k)).pair ((Ready.fst (initialFields k)).pair ((Ready.pair (seedValue k)
    ((Ready.fst (timestamp k)).pair (Ready.pair (information k) (calculate k))))))

end OnlineRTSP.Bit
