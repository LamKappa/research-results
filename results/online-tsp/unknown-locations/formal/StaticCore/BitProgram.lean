import StaticCore.RawOutput
namespace OnlineRTSP.Bit
open Stack

class Codec (A : Type) where
  encode : A → Expr

export Codec (encode)

instance exprCode : Codec Expr := ⟨id⟩
instance boolCode : Codec Bool := ⟨bit⟩
instance oneCode : Codec Unit := ⟨fun _ => .tip⟩

variable {A B C D I J : Type}

instance prodCode [Codec A] [Codec B] : Codec (A × B) :=
  ⟨fun a => .node (encode a.1) (encode a.2)⟩
instance listCode [Codec A] : Codec (List A) :=
  ⟨fun l => chain (l.map encode)⟩
instance optCode [Codec A] : Codec (Option A) :=
  ⟨fun x => match x with
  | none => .tip
  | some a => .node (encode a) .tip⟩

variable [Codec A] [Codec B] [Codec C] [Codec D]

def width (x : A) := weight (encode x)
def Ready (n : I → Nat) (s : I → Expr) (y : I → A) := PT n s (fun i => encode (y i))
def PolyTime (f : A → B) := Ready width encode f

theorem width_pair (a : A) (b : B) : width (a,b)=width a+width b+1 := weight_node .. 
theorem width_nil : width ([] : List A)=1 := rfl
theorem width_cons (a : A) (l : List A) :
    width (a::l) = width a+width l + 1 := weight_node ..
theorem width_bool (x : Bool) : width x ≤ 3 := weight_bit x

theorem width_length (l : List A) : l.length+1 ≤ width l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih => rw [width_cons,List.length_cons];omega

theorem width_append (l j : List A) : width (l++j)+1=width l+width j := by
  induction l with
  | nil => rw [List.nil_append,width_nil];omega
  | cons a l ih => rw [List.cons_append,width_cons,width_cons];omega

theorem width_reverse (l : List A) : width l.reverse=width l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have p := width_append l.reverse [a]
    rw [width_cons,width_nil,ih] at p
    rw [List.reverse_cons,width_cons];omega

theorem width_mem {l : List A} {a : A} (h : a ∈ l) : width a ≤ width l := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rw [width_cons]
    rcases List.mem_cons.mp h with e|e
    · subst a;omega
    · have := ih e;omega

theorem width_list {l : List A} {M : Nat} (bd : ∀ v ∈ l, width v ≤ M) :
    width l ≤ (M+1)*l.length+1 := by
  induction l with
  | nil => rw [width_nil,List.length_nil,Nat.mul_zero];decide
  | cons a l ih =>
    have := ih (fun v h => bd v (.tail a h));have := bd a (.head l)
    rw [width_cons,List.length_cons,Nat.mul_succ];omega

variable {n : I → Nat} {s : I → Expr} {a a' : I → A} {b : I → B} {f : A → B}

theorem Ready.bound (h : Ready n s a) : Bounded n (fun i => width (a i)) := PT.range h
theorem Ready.input (h : Ready n s a) : Bounded n (fun i => weight (s i)) := PT.domain h
theorem Ready.const (h : Ready n s a) (v : B) : Ready n s (fun _ => v) := PT.const h.input _
theorem Ready.same (h : Ready n s a) (e : ∀ i, a i=a' i) : Ready n s a' := by
  rw [←funext e];exact h
theorem Ready.recode (h : Ready n s a) (e : ∀ i, encode (a i)=encode (b i)) :
    Ready n s b := PT.same h e
theorem Ready.reindex (h : Ready n s a) (v : J → I) :
    Ready (fun j => n (v j)) (fun j => s (v j)) (fun j => a (v j)) := PT.reindex h v
theorem Ready.id (h : Bounded n (fun i => width (a i))) :
    Ready n (fun i => encode (a i)) a := PT.id h
theorem Ready.map (h : Ready n s a) (g : PolyTime f) : Ready n s (fun i => f (a i)) :=
  PT.seq h ((PT.reindex g a).scale h.bound)
theorem Ready.pair (h : Ready n s a) (g : Ready n s b) : Ready n s (fun i => (a i,b i)) :=
  PT.pair h g

theorem Ready.fst {v : I → A × B} (h : Ready n s v) : Ready n s (fun i => (v i).1) :=
  PT.fst (z:=fun i => encode (v i).2) h
theorem Ready.snd {v : I → A × B} (h : Ready n s v) : Ready n s (fun i => (v i).2) :=
  PT.snd (y:=fun i => encode (v i).1) h

theorem Ready.cons {l : I → List A} (h : Ready n s a) (t : Ready n s l) :
    Ready n s (fun i => a i :: l i) := PT.pair h t
theorem Ready.some (h : Ready n s a) : Ready n s (fun i => Option.some (a i)) :=
  PT.pair h (PT.const h.input .tip)

theorem Ready.ite {c : I → Bool} (t : Ready n s c) (yes : Ready n s a) (no : Ready n s a') :
    Ready n s (fun i => if c i then a i else a' i) :=
  (PT.iteBoth (b:=c) t yes no).same (fun i => by dsimp only;split <;> rfl)

theorem PolyTime.id : PolyTime (fun a : A => a) := Ready.id (Bounded.base _)
theorem PolyTime.asReady (h : PolyTime f) : Ready width encode f := h
theorem PolyTime.const (v : B) : PolyTime (fun _ : A => v) := (PolyTime.id (A:=A)).asReady.const v
theorem PolyTime.congr (h : PolyTime f) {g : A → B} (e : ∀ a, f a=g a) :
    PolyTime g := Ready.same h e

end OnlineRTSP.Bit
