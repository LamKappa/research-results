import RP.Tempo.TreeOps
import Mathlib.Data.Nat.Bits
namespace Tempo.Bin
open Cell

/-- For mathematical data used in a proof of execution,
only the actual tree is available to instructions. -/
class Form (α : Type) where enc : α → Cell
export Form (enc)

instance : Form Cell := ⟨id⟩
def bundle {α : Type} [Form α] : List α → Cell
 | [] => .tip
 | a::t => node (enc a) (bundle t)
instance {α : Type} [Form α] : Form (List α) := ⟨bundle⟩
instance {α β : Type} [Form α] [Form β] : Form (α × β) :=
  ⟨fun p => node (enc p.1) (enc p.2)⟩
instance : Form Bool := ⟨fun b => if b then node tip tip else tip⟩
instance : Form ℕ := ⟨fun a => enc a.bits⟩

def length {α : Type} [Form α] (a : α) := (enc a).size

variable {α β : Type} [Form α] [Form β]

@[simp] theorem codePair (a : α) (b : β) : enc (a,b)=node (enc a) (enc b) := rfl
@[simp] theorem codeCons (a : α) (b : List α) : enc (a::b)=node (enc a) (enc b) := rfl
@[simp] theorem codeNil : enc ([]:List α)=tip := rfl
@[simp] theorem falseCode : enc false=tip := rfl
@[simp] theorem trueCode : enc true=node tip tip := rfl
@[simp] theorem codeBool (a : Bool) : (enc a).yes=a := by cases a <;> rfl
@[simp] theorem lengthPair (a : α) (b : β) :
    length (a,b) = 1 + length a + length b := rfl
@[simp] theorem lengthCons (a : α) (b : List α) :
    length (a::b) = 1 + length a + length b := rfl
@[simp] theorem lengthNil : length ([]:List α)=0 := rfl

theorem count (l : List α) : l.length ≤ length l := by
  induction l <;> simp only [List.length_nil,List.length_cons,lengthCons,lengthNil] <;> omega

theorem member {l : List α} {a : α} (ha : a ∈ l) : length a ≤ length l := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    rw [lengthCons]
    rcases List.mem_cons.mp ha with rfl|ha
    · omega
    have := ih ha
    omega

@[simp] theorem lengthAppend (l r : List α) : length (l++r) = length l + length r := by
  induction l <;> simp [*,Nat.add_assoc]

theorem portion {l r : List α} (h : l <:+ r) : length l ≤ length r := by
  obtain ⟨t,rfl⟩ := h
  rw [lengthAppend]
  omega

theorem account {l : List α} {n : ℕ} (h : ∀ a ∈ l,length a ≤ n) :
    length l ≤ l.length*(1+n) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    have := h a List.mem_cons_self
    rw [lengthCons,List.length_cons,Nat.succ_mul l.length]
    omega

def values {I : Type} (x : I → α) := fun i => enc (x i)
def width {I : Type} (x : I → α) := fun i => length (x i)
def Easy {I : Type} (x : I → Cell) (v : I → α) := Good x (values v)
def Pass {I J : Type} (x : I → Cell) (y : J → Cell) (j : J → I) :=
  Good y (fun i => x (j i))

variable {I J K : Type} {x : I → Cell} {y : J → Cell} {j : J → I}
    {v : I → α} {w : I → β}

theorem Pass.comp {z : K → Cell} {k : K → J} (h : Pass x y j) (g : Pass y z k) :
    Pass x z (fun i => j (k i)) :=
  Good.join g (Good.pull h k)

namespace Easy
theorem get (h : Easy x v) : Good x (fun i => enc (v i)) := h
theorem bound (h : Easy x v) : Small (scale x) (width v) := h.get.bound
theorem const (x : I → Cell) (v : α) : Easy x (fun _ => v) := Good.fixed .. 
theorem post (h : Easy x v) {u : I → α} (e : ∀ i,v i=u i) : Easy x u := by
  rw [← funext e];exact h
theorem via (h : Easy x v) (g : Pass x y j) : Easy y (fun i => v (j i)) :=
  Good.join g (h.get.pull _)
theorem pull (h : Easy x v) (f : J → I) : Easy (fun i => x (f i)) (fun i => v (f i)) :=
  h.get.pull _
theorem pair (h : Easy x v) (g : Easy x w) : Easy x (fun i => (v i,w i)) :=
  h.get.link g
theorem cons {l : I → List α} (h : Easy x v) (g : Easy x l) :
    Easy x (fun i => v i::l i) := h.get.link g
theorem fst {u : I → α × β} (h : Easy x u) : Easy x (fun i => (u i).1) :=
  Good.left (z:=fun i => enc (u i).2) h
theorem snd {u : I → α × β} (h : Easy x u) : Easy x (fun i => (u i).2) :=
  Good.right (y:=fun i => enc (u i).1) h
end Easy
end Tempo.Bin
