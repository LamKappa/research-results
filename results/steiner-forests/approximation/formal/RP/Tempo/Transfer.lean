import RP.Tempo.Wires

namespace Tempo.Stack
open Port Bin Cell

/-- A one opens two children and consumes one slot. A zero consumes one
slot. The stack of unused slots is unary. -/
def ingest := Cmd.branch data .one
  (.pop data ⨟ .push rev true ⨟ .push count false)
  (.pop data ⨟ .push rev false ⨟ .pop count)

theorem capture (c : Cell) (A B P W K : Tape) :
    Prefix count .busy ingest ⟨c.wire++A,B,P,W,false::K⟩
      ⟨A,B,P,c.wire.reverse++W,K⟩ (7*c.wire.length) := by
  induction c generalizing A W K with
  | tip =>
    apply Prefix.one (m:=6) rfl
    exact Does.byTime (.no rfl (.seq (.pop ..) (.seq (.push ..) (.pop ..))))
  | node a b ia ib =>
    have head : Prefix count .busy ingest
        ⟨true::(a.wire++(b.wire++A)),B,P,W,false::K⟩
        ⟨a.wire++(b.wire++A),B,P,true::W,false::false::K⟩ 7 := by
      apply Prefix.one (m:=6) rfl
      exact Does.byTime (.yes rfl (.seq (.pop ..) (.seq (.push ..) (.push ..))))
    have hs := head.next (ia (b.wire++A) (true::W) (false::K))
    have he := hs.next (ib A (a.wire.reverse++(true::W)) K)
    simp only [Cell.wire,List.cons_append,List.append_assoc,List.reverse_cons,
      List.reverse_append,List.length_cons,List.length_append]
    exact he.more (by omega)

inductive Mode | erase | move | copy
def send (m : Mode) (b : Bool) :=
  Cmd.pop rev ⨟ match m with
    | .erase => .skip
    | .move => .push temp b
    | .copy => .push data b ⨟ .push temp b

def spend (m : Mode) := Cmd.branch rev .one (send m true) (send m false)
def leftOut (m : Mode) (bits suffix : Tape) :=
  match m with
  | .copy => bits ++ suffix
  | _ => suffix
def rightOut (m : Mode) (bits suffix : Tape) :=
  match m with
  | .erase => suffix
  | _ => bits ++ suffix

theorem sendBit (m : Mode) (b : Bool) (A B P W : Tape) :
    Does (spend m) ⟨A,B,P,b::W,[]⟩
      ⟨leftOut m [b] A,rightOut m [b] B,P,W,[]⟩ 6 := by
  cases b <;> cases m
  · exact (Does.byTime (.no rfl (.seq (.pop ..) (.skip _)))).enlarge (by decide)
  · exact (Does.byTime (.no rfl (.seq (.pop ..) (.push ..)))).enlarge (by decide)
  · exact Does.byTime (.no rfl (.seq (.pop ..) (.seq (.push ..) (.push ..))))
  · exact (Does.byTime (.yes rfl (.seq (.pop ..) (.skip _)))).enlarge (by decide)
  · exact (Does.byTime (.yes rfl (.seq (.pop ..) (.push ..)))).enlarge (by decide)
  · exact Does.byTime (.yes rfl (.seq (.pop ..) (.seq (.push ..) (.push ..))))

theorem stream (m : Mode) (A B P W : Tape) :
    Does (.loop rev .busy (spend m)) ⟨A,B,P,W,[]⟩
      (state (leftOut m W.reverse A) (rightOut m W.reverse B) P)
      (7*W.length+1) := by
  induction W generalizing A B with
  | nil =>
    cases m <;> exact Does.byTime (.halt rfl)
  | cons b W ih =>
    have h := (sendBit m b A B P W).yesLoop
      (ih (leftOut m [b] A) (rightOut m [b] B)) rfl
    have he : 7*(b::W).length+1=1+6+(7*W.length+1) := by rw [List.length_cons];omega
    rw [he]
    cases m <;> simpa [leftOut,rightOut] using h

def transfer (m : Mode) :=
  .push count false ⨟ .loop count .busy ingest ⨟ .loop rev .busy (spend m)

theorem transport (m : Mode) (a : Cell) (A B P : Tape) :
    Does (transfer m) (state (a.wire++A) B P)
      (state (leftOut m a.wire A) (rightOut m a.wire B) P)
      (14*a.wire.length+5) := by
  have h := (capture a A B P [] []).finish rfl
  rw [List.append_nil] at h
  have g := stream m A B P a.wire.reverse
  rw [List.reverse_reverse,List.length_reverse] at g
  have p : Does (.push count false) (state (a.wire++A) B P)
      ⟨a.wire++A,B,P,[],[false]⟩ 1 := Does.byTime (.push ..)
  exact (p.next (h.next g)).enlarge (by omega)
end Tempo.Stack
