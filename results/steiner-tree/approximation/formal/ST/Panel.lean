import ST.Protect
namespace ST
open Deal Local

def Obs.lane (x : Obs) : Lane :=
  if x.h=1 then if x.s=0 then .p else .q else
    if x.s=0 then .l else if x.s=1 then .r else if x.s=2 then .x else .u

def Obs.initial (x : Obs) : ℕ :=
  if x.h=1 then if x.s=0 then 2 else 1 else
    if x.s=0 then x.h+1 else if x.s=1 then x.h else x.h-1

def Obs.lock (x : Obs) (i j : ℕ) : ℕ :=
  if x.s=2 then min (i+1) (x.h-1) else if x.s=3 then min (j+1) (x.h-1) else 1

def addressOK (x : Obs) : Prop := 1 ≤ x.h ∧ x.s < slotCount x.h

set_option maxHeartbeats 3000000 in
theorem Obs.exact (x : Obs) (ok : addressOK x) (i j : ℕ) (fld : Field) :
    Lane.unit (3+i+j) x.initial (x.lock i j) x.lane fld =
      report 0 i j fld x.h x.s := by
  obtain ⟨h,s,c⟩ := x
  change 1 ≤ h ∧ s < slotCount h at ok
  have z : side 0=0 := rfl
  have a : fstArm 0=0 := rfl
  have b : sndArm 0=1 := rfl
  by_cases e : h=1
  · subst h
    change 1 ≤ 1 ∧ s<2 at ok
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl <;> cases fld <;>
      simp [lane,Lane.unit,report,fee,deep,z,a,b]
  have h2 : 2≤h := by omega
  rw [slotCount,ite_eq_right e] at ok
  rcases (show s=0 ∨ s=1 ∨ s=2 ∨ s=3 by omega) with rfl|rfl|rfl|rfl <;> cases fld <;>
    simp [initial,lock,lane,Lane.unit,report,fee,deep,z,a,b,e,h2,other,cap]

namespace Branch
variable {V : Type} [DecidableEq V] {w : World V} {t l r : Branch V} {up v : V}
    {A G : Finset V} {s n : ℕ} {p : ℝ} {x : Reading V}
    {b : Option V} {D : MapOn V}

omit [DecidableEq V] in
theorem wing_form (j : x∈wingList s t p) :
    (x.obs.h=1 ∧ x.obs.s=s ∧ x.key=t.root) ∨
    (2 ≤ x.obs.h ∧ t.Fork ∧ (x.obs.s=s ∨ x.obs.s=s+2)) := by
  cases t with
  | leaf v => rw [List.mem_singleton.mp j]; exact .inl ⟨rfl,rfl,rfl⟩
  | node v m l a r b =>
    rcases List.mem_cons.mp j with rfl|j
    · exact .inl ⟨rfl,rfl,rfl⟩
    rcases List.mem_append.mp j with j|j
    · exact .inr ⟨(beam_shape j).2,trivial,.inl (beam_shape j).1⟩
    exact .inr ⟨(beam_shape j).2,trivial,.inr (beam_shape j).1⟩

omit [DecidableEq V] in
theorem wing_address (j : x∈wingList s t p) (hs : s<2) : addressOK x.obs := by
  unfold addressOK slotCount
  rcases wing_form j with ⟨e,f,_⟩|⟨a,_,b⟩ <;> split <;>omega

theorem Built.wing_mask (z : Built D t up b) (h : t.Fresh) (j : x∈wingList s t p) :
    (Branch.ink D x.key t.anchor = decide (x.obs.s=s)) ∧
    (Branch.ink D x.key t.alternate = decide (x.obs.h=1 ∨ x.obs.s=s+2)) := by
  have first : Branch.ink D t.root t.anchor = true ∧ Branch.ink D t.root t.alternate = true :=
    ⟨z.head,by rw [z.ink];exact decide_eq_true t.alt_in⟩
  cases t with
  | leaf v =>
    rw [List.mem_singleton.mp j]; simpa [root] using first
  | node v m l a r b =>
    rcases List.mem_cons.mp j with rfl|j
    · simpa [root] using first
    rw [anchor,alternate]
    rcases List.mem_append.mp j with j|j
    · have i := beam_trail j
      have q := (z.left.away_trail h.1 (trail_in i)).mpr i
      have k := z.left.off (trail_in i) h.r_out
      rw [q,k,(beam_shape j).1,decide_eq_true rfl,decide_eq_false
        (by have := (beam_shape j).2;omega)]
      exact ⟨rfl,rfl⟩
    have i := beam_trail j
    have q := (z.right.away_trail h.2.1 (trail_in i)).mpr i
    have k := z.right.off (trail_in i) h.l_out
    rw [q,k,(beam_shape j).1,decide_eq_true (Or.inr rfl),decide_eq_false (by omega)]
    exact ⟨rfl,rfl⟩

theorem Entry.wing_pop (e : Entry w t up none A) (h : t.ready) (hs : s<2)
    (count : A.card = 2-s) (j : x∈wingList s t p) :
    (w.on x.key).card = x.obs.initial := by
  rw [e.wing_load h j,count,Obs.initial]
  have z := wing_form j
  split_ifs <;> omega

theorem Entry.wing_guard (e : Entry w t up none A) (h : t.ready) (hs : s<2)
    (nonempty : A.Nonempty) (sub : A⊆G) (top : t.root∈G)
    (i j : ℕ) (gd : ∀ u∈t.guards (if s=0 then i else j), u∈G)
    (h' : x∈wingList s t p) :
    x.obs.lock i j ≤ (w.on x.key ∩ G).card := by
  apply le_trans _ (e.underlying h nonempty sub top gd h')
  unfold Obs.lock
  have form := wing_form h'
  split_ifs <;> omega

end Branch
end ST
