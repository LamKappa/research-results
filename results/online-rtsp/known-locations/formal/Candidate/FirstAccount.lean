import Candidate.EntryLoss
namespace OnlineRTSP.Advance
open Network Deterministic Listing
variable {V : Type} [DecidableEq V] {d : Space V} {pool vs left done : List V}
    {o x y : V} {u v : List V × List V} {r r' : V → Rat}
    {F R L P D B S N Z W H K G Y X q c p a w time now : Rat}
    {inside : Bool} {plan : Option (List V × List V)}
variable {se : List (Geo.Ball V)} {s t : Geo.Stage V}
    {line taken X : List V} {parts rem pairs paid : V→List V}
    {lots : V→Lot} {over : V→Rat} {entry : Test} {z : Record16} {head : Bool} {C : Rat}

theorem individual {I : Type} {l : List I} {x : I} {f : I→Rat} (m : x∈l)
    (a : ∀ z∈l,0≤f z) : f x≤sumOn l f := by
  induction l with
  | nil => contradiction
  | cons y l ih =>
    change _≤f y+sumOn l f
    have b := a _ (.head _)
    have t : ∀ z∈l,0≤f z := fun z g => a _ (.tail _ g)
    rcases List.mem_cons.mp m with rfl|k
    · have := nn_sum t;grind
    · have := ih k t;grind

omit [DecidableEq V] in
theorem Settlement.proportions (h : Settlement d parts lots over rem X taken line)
    (hit : x∈X) :
    (lots x).initial-trim lots X-debit lots over X≤charge lots over x := by
  have a := individual (f:=fun y => (lots y).saving) hit
    (fun v m => (Lot.legal (h.terms v m) (h.used v m)).2.2.2.1)
  have b := individual (f:=fun y => (lots y).used (over y)) hit
    (fun v m => (Lot.legal (h.terms v m) (h.used v m)).2.2.2.2.1)
  unfold trim debit charge Lot.assigned;grind

theorem head_seen (done l : List V) (rem : V→List V) (charge : V→Rat)
    (nn : ∀ x∈l,0≤charge x) :
    let u := lead (Geo.serviceLine done rem charge l)
    0≤u ∧ ((∀ x∈l,charge x=0) ∨ ∃ x∈l,0<charge x ∧ u=charge x) := by
  induction l with
  | nil => exact ⟨Rat.le_refl,.inl (by simp)⟩
  | cons a l ih =>
    have t := ih (fun x m => nn x (.tail _ m))
    change 0≤topBasis (charge a) _ ∧ _
    by_cases e : 0<charge a
    · have z : lead (Geo.serviceLine done rem charge (a::l))=charge a := by
        change topBasis (charge a) _=_;rw [topBasis,ite_eq_left e]
      exact ⟨by rw [topBasis,ite_eq_left e];exact Rat.le_of_lt e,.inr ⟨a,.head _,e,z⟩⟩
    · have q := nn a (.head _)
      have z : lead (Geo.serviceLine done rem charge (a::l))=
          lead (Geo.serviceLine done rem charge l) := by
        change topBasis (charge a) _=_;rw [topBasis,ite_eq_right e];rfl
      refine ⟨by rw [topBasis,ite_eq_right e];exact t.1,?_⟩
      rw [z]
      rcases t.2 with h|⟨x,m,p,u⟩
      · exact .inl (by intro x v;rcases List.mem_cons.mp v with rfl|w;grind;exact h _ w)
      · exact .inr ⟨x,.tail _ m,p,u⟩

def FirstBill (lots : V→Lot) (X line : List V) (entry : Test) : Prop :=
  0∈entry.heads ∨
  (∃ j l, line=j::l ∧ (lots j).initial∈entry.heads) ∨
  (∃ x∈X, (lots x).listed=true) ∧ (∀ v∈X,(lots v).listed=true → (lots v).initial∈entry.heads)

theorem Settlement.first (h : Settlement d parts lots over rem X taken line)
    (e : FirstBill lots X line entry) (done : List V) :
    ∃ v∈entry.heads,v-trim lots X-debit lots over X≤
      lead (Geo.serviceLine done rem (charge lots over) line) := by
  have inc : line ⊆ X := fun _ m => h.order.subset (List.mem_append_right _ m)
  have n := h.columns
  have t := head_seen done line rem (charge lots over) (fun v m => n.2.2.2.1 v (inc m))
  rcases e with yes|⟨j,l,rfl,q⟩|⟨⟨x,m,a⟩,q⟩
  · exact ⟨_,yes,by have := n.1;have := n.2.1;have := t.1;grind⟩
  · refine ⟨_,q,Rat.le_trans (h.proportions (inc (.head _))) ?_⟩
    by_cases p : 0<charge lots over j
    · change _≤topBasis (charge lots over j) _
      rw [topBasis,ite_eq_left p];exact Rat.le_refl
    · exact Rat.le_trans (by grind : charge lots over j≤0) t.1
  · rcases t.2 with u|⟨j,b,z,y⟩
    · have c : charge lots over x=0 := by
        rcases List.mem_append.mp (h.order.symm.subset m) with v|v
        · exact h.off x v
        · exact u x v
      exact ⟨_,q x m a,Rat.le_trans (h.proportions m) (by rw [c];exact t.1)⟩
    · have v : (lots j).listed=true := by
        cases e : (lots j).listed with
        | true => rfl
        | false =>
          have k : charge lots over j=0 := Lot.assigned_to _ _ e
          rw [k] at z;contradiction
      exact ⟨_,q j (inc b) v,by rw [y];exact h.proportions (inc b)⟩

end OnlineRTSP.Advance

