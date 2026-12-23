import Candidate.CheckedShape
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {F : A→Record16} {G : B→Record16} {c : List Coord}

structure Packed (l : List A) (h : A→Rat) (x : Nat) : Prop where
  safe : ∀ i∈l,valid (h i)=true
  eq : grid l (fun i => ticket (h i))=x

def laneTest (l : List A) (h : A→Rat) (x : Nat) :=
  l.all (fun i => valid (h i)) && (grid l (fun i => ticket (h i))==x)
theorem pack {h : A→Rat} (k : laneTest l h x=true) : Packed l h x :=
  ⟨List.all_eq_true.mp (Bool.and_eq_true_iff.mp k).1,eq_of_beq (Bool.and_eq_true_iff.mp k).2⟩

theorem repeatValue {y : Rat} (ok : valid y=true) :
    Packed l (fun _ => y) (repeatDigit (ticket y) l.length) :=
  ⟨fun _ _ => ok,(repeated l _).symm⟩

variable {vals : List Nat}

structure Woven (l : List A) (F : A→Record16) (c : List Coord) (vals : List Nat) : Prop where
  safe : ∀ i∈l,covered (F i) c=true
  equal : columnsOf l F c=vals

theorem Woven.start : Woven l F [] [] := ⟨fun _ _ => rfl,rfl⟩

theorem Woven.put {f : Coord} (a : Packed l (fun i => f (F i)) x)
    (b : Woven l F c vals) : Woven l F (f::c) (x::vals) := by
  refine ⟨fun i h => Bool.and_eq_true_iff.mpr ⟨a.safe i h,b.safe i h⟩,?_⟩
  rw [columnsOf,List.map_cons,a.eq]
  exact congrArg (List.cons x) b.equal

theorem Woven.finish (h : Woven l F features vals) :
    Sealed l F ⟨l.length,vals⟩ := ⟨h.safe,congrArg (Sheet.mk l.length) h.equal⟩

theorem map_rolls (l : List A) (F : B→Record16) (f : A→B) :
    rolls (l.map f) F=rolls l (fun i => F (f i)) := by
  unfold rolls columnsOf
  rw [List.length_map]
  apply congrArg (Sheet.mk _)
  apply List.map_congr_left
  exact fun _ _ => grid_map _ _ _ _

theorem map_seal {s : Sheet} (f : A→B) (v : Sealed l (fun i => G (f i)) s) :
    Sealed (l.map f) G s := by
  refine ⟨?_,(map_rolls l G f).trans v.precise⟩
  intro b m
  obtain ⟨i,h,rfl⟩ := List.mem_map.mp m
  exact v.ready i h

def money (v : Cash) (u : Nat) :=
  (prices slots u).all fun x => decide (Slot.read v x.1≤priceAt x.2)

theorem priced {F : A→Fee} {s : Sheet} {v : Cash} (h : Sealed l (fun i => (F i).line) s)
    (live : l≠[]) (eq : ∀ i∈l,(F i).price=v) (ok : money v u=true) :
    Rows (l.map F) s u := by
  refine ⟨map_seal F h,by simpa using live,?_⟩
  apply List.all_eq_true.mpr
  intro b m
  apply List.all_eq_true.mpr
  intro e t
  obtain ⟨i,j,rfl⟩ := List.mem_map.mp t
  rw [eq i j];exact List.all_eq_true.mp ok _ m

end OnlineRTSP.Deterministic.Columns

