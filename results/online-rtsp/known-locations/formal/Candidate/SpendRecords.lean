import Candidate.PrimeCausal
namespace OnlineRTSP.HeadRule
open Network Listing Deterministic Bernstein

variable {x y p q b d w a u v X Y H R V D T S Z L U G : Rat}
    {m n k i j : Nat} {f g : Bernstein.Pack} {A B : Level} {tag : Bool}
variable {Y0 : Type} [DecidableEq Y0] {d0 : Network.Space Y0} {pool vs left : List Y0}
    {o : Y0} {π σ : Y0 → Rat} {time now : Rat} {episode : Refill.Episode Y0}
    {out alt : Listing.Output Y0} {fuel : Nat}
variable {job : Listing.Station Y0} {g0 : Enclose.Book} {l : List (Listing.Station Y0)}
    {parts : Y0 → List Y0} {x0 home : Y0} {tr : Listing.Trip Y0}

abbrev Front (V : Type) := Listing.Record V

def light (v : Leg Y0) := decide (¬0<v.2.2.2.1)
def headOn (g : Enclose.Book) (d : Space Y0) (pool : List Y0) (π : Y0 → Rat)
    (v : Leg Y0) : Listing.Output Y0 :=
  advanced g d pool π v.2 (v.1.2.1+d.d v.1.1 v.2.1) v.1.2.2.2.1 v.1.2.2.2.2.1

def fromMain (g : Enclose.Book) (d : Space Y0) (pool : List Y0) (π : Y0 → Rat)
    (home : Y0) (last : Listing.State Y0) : List (Leg Y0) → Listing.Trip Y0
  | [] => goHome d last.1 home last.2.1
  | v::l =>
    let w := headOn g d pool π v
    connect v.2.1 v.1.2.1 w
      (walk g d pool π home (l.map Prod.snd) v.2.1 w.1.1 w.2.1 w.2.2.1 w.2.2.2.1)

def recorded (g : Enclose.Book) (d : Space Y0) (pool : List Y0) (π : Y0 → Rat)
    (home : Y0) (f : Front Y0) :=
  let pre := f.2.takeWhile light
  let z := fromMain g d pool π home f.1 (f.2.dropWhile light)
  (z.1,pre.flatMap (driveLeg g d pool π)++z.2.1,pre.map (readLeg g d pool π)++z.2.2)

def predicted (g : Enclose.Book) (d : Space Y0) (pool : List Y0) (π : Y0 → Rat)
    (x : Y0) (time b : Rat) (l : List (Listing.Station Y0)) :=
  frame g d pool π (x,time,false,sizeOfList l,b,0) l

theorem empty_frame (g : Enclose.Book) (d : Space Y0) (pool : List Y0) (π : Y0 → Rat)
    (x : Y0) (time b : Rat) (a : Listing.Station Y0) (l : List (Listing.Station Y0))
    (e : ¬0<a.2.2.1) :
    let v := ((x,time,false,sizeOfList (a::l),b,(0:Rat)),a)
    let t := (readLeg g d pool π v).1.1
    let f := predicted g d pool π a.1 t b l
    predicted g d pool π x time b (a::l)=(f.1,v::f.2) := by
  let z := handle g d pool π a false (time+d.d x a.1) (sizeOfList (a::l)) b 0
  have c : z.2=(false,b,(0:Rat),(0:Rat),([]:Listing.Journal)) := by
    unfold z;rw [handle,bare,ite_eq_right e];rfl
  have j : jump g d pool π a (x,time,false,sizeOfList (a::l),b,0)=
      (a.1,z.1.1,false,sizeOfList l,b,0) := by
    change (a.1,z.1.1,z.2.1,sizeOfList (a::l)-a.2.2.1,z.2.2.1,z.2.2.2.1)=_
    rw [c,remove_size]
  rw [predicted,frame,j];rfl

theorem touch_head (g : Enclose.Book) (d : Space Y0) (pool : List Y0) (π : Y0 → Rat)
    (x : Y0) (time b : Rat) (a : Listing.Station Y0) (l : List (Listing.Station Y0))
    (e : 0<a.2.2.1) :
    let v : Leg Y0 := ((x,time,false,sizeOfList (a::l),b,0),a)
    let z := frame g d pool π (jump g d pool π a v.1) l
    let f := predicted g d pool π x time b (a::l)
    f.2.takeWhile light=[] ∧ f.2.dropWhile light=v::z.2 := by
  let v : Leg Y0 := ((x,time,false,sizeOfList (a::l),b,0),a)
  have n : light v=false := decide_eq_false (fun n => n e)
  let r := (frame g d pool π (jump g d pool π a v.1) l).2
  change (v::r).takeWhile light=[] ∧ (v::r).dropWhile light=v::r
  exact ⟨List.takeWhile_cons_of_neg (by rw [n];decide),List.dropWhile_cons_of_neg (by rw [n];decide)⟩

theorem same_record (g : Enclose.Book) (d : Space Y0) (pool : List Y0) (π : Y0 → Rat)
    (home x : Y0) (time b : Rat) (l : List (Listing.Station Y0)) :
    recorded g d pool π home (predicted g d pool π x time b l)=boosted g d pool π home b l x time := by
  induction l generalizing x time with
  | nil => rfl
  | cons a l ih =>
    by_cases e : 0<a.2.2.1
    · obtain ⟨left,right⟩ := touch_head g d pool π x time b a l e
      rw [recorded,left,right,boosted,ite_eq_left e]
      simp only [fromMain,frame_stations,List.flatMap_nil,List.nil_append,List.map_nil]
      rfl
    · have pre := empty_frame g d pool π x time b a l e
      let v : Leg Y0 := ((x,time,false,sizeOfList (a::l),b,0),a)
      have n : light v=true := decide_eq_true e
      rw [pre,boosted,ite_eq_right e]
      dsimp only
      rw [←ih]
      have h1 := List.takeWhile_cons_of_pos (p:=light) (a:=v)
        (l:=(predicted g d pool π a.1 (readLeg g d pool π v).1.1 b l).2) n
      have h2 := List.dropWhile_cons_of_pos (p:=light) (a:=v)
        (l:=(predicted g d pool π a.1 (readLeg g d pool π v).1.1 b l).2) n
      dsimp only [recorded]
      rw [h1,h2,List.flatMap_cons,List.map_cons]
      simp only [driveLeg,List.cons_append,List.append_assoc];rfl

end OnlineRTSP.HeadRule

