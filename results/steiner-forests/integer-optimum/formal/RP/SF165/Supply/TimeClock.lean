import RP.SF165.Supply.TimeMachine
/-! The number of live stack jobs, and the time to carry an early order,
are bounded by explicit functions of the public data. -/

/- TimeBoundStep -/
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

variable {p : Frame g f H}


def bounded (X : Finset T) (bs : Boxes T) :=
  bs.length ≤ X.card ∧ Inside X bs
def good (X : Finset T) (s : Stamp T) :=
  (s.1.1 ⊆ X ∧ s.1.2 ⊆ X) ∧ bounded X s.2

def fits (X : Finset T) : Job V T → Prop
  | .inl (bs,_,_) => bounded X bs
  | .inr (.inl (s,_,_)) => good X s
  | .inr (.inr (.inl (s,_,_,_,n))) => good X s ∧ n ≤ 2*X.card+1
  | .inr (.inr (.inr S)) => S.1 ⊆ X

def stable (X : Finset T) (n : ℕ) (p : Frame g f H) :=
  p.1.claims ⊆ X ∧ p.2.length ≤ n ∧ ∀ j ∈ p.2,fits X j

omit [DecidableEq T] [QCode T] in
theorem bounded.unwrap (h : bounded X (z::bs)) : good X (z,bs) :=
  ⟨h.2 z List.mem_cons_self, (Nat.le_succ _).trans h.1,h.2.shift⟩

omit [Fintype V] [DecidableEq V] [QCode V] [Fintype E] [DecidableEq T] [QCode T] in
theorem stable.pad (h : stable X k p) (e : k≤n) : stable X n p :=
  ⟨h.1,h.2.1.trans e,h.2.2⟩

omit [QCode V] [DecidableEq T] [QCode T] in
theorem stable.pass (h : A.claims ⊆ X) (x y : V) (n : ℕ) :
    stable X n (Dispatch.pay A x y,[]) :=
  ⟨h,Nat.zero_le _,by simp⟩

omit [Fintype V] [DecidableEq V] [QCode V] [Fintype E] [DecidableEq T] [QCode T] in
theorem stable.one (h : A.claims ⊆ X) (hj : fits X i) (e : 1 ≤ n) :
    stable X n (A,[i]) :=
  ⟨h,e,fun _ hu => (List.mem_singleton.mp hu).symm ▸ hj⟩

theorem sized (Y U : T → ℚ) (C : Dial) (h : good X s)
    (e : A.claims ⊆ X) {j : Spec V T} (hj : j.2.2.1 ⊆ X) :
    stable X (lengthBound C+1) (A,unpack g f Y U C s j) := by
  refine ⟨e,?_,?_⟩
  · dsimp only [unpack]
    rw [List.length_append,List.length_map]
    exact Nat.add_le_add_right (legs_bound ..) _
  intro i hi
  rcases List.mem_append.mp hi with ht|ht
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
    exact h
  rw [List.mem_singleton.mp ht]
  exact hj

omit [Fintype V] [DecidableEq V] [QCode V] [Fintype E] [DecidableEq T] [QCode T] in
theorem stable.extend (h : stable X n p)
    (e : ∀ j ∈ r,fits X j) : stable X (n+r.length) (Road.extend p r) := by
  refine ⟨h.1,?_,fun j he => (List.mem_append.mp he).elim (h.2.2 j) (e j)⟩
  dsimp only [Road.extend];rw [List.length_append]
  exact Nat.add_le_add_right h.2.1 _

omit [Fintype V] [DecidableEq V] [QCode V] [Fintype E] [DecidableEq T] [QCode T] in
theorem stable.snoc (h : stable X n p) (he : fits X i) :
    stable X (n+1) (Road.extend p [i]) :=
  h.extend (fun _ e => (List.mem_singleton.mp e).symm ▸ he)

def stepSize (C : Dial) := lengthBound C+2
theorem tick_start (Y U : T → ℚ) (C : Dial) (a b : V)
    (e : A.claims ⊆ X) (h : bounded X bs) :
    stable X (stepSize C) (startOne Y U C A bs a b) := by
  cases bs with
  | nil => exact stable.pass e _ _ _
  | cons z bs =>
    rw [startOne]
    dsimp only [openGate]
    split
    · exact stable.pass e _ _ _
    have hm := card_le_card h.unwrap.1.2
    exact stable.one e ⟨h.unwrap,(track_bound ..).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ hm) _)⟩ (by unfold stepSize;omega)

theorem tick_leg (Y U : T → ℚ) (C : Dial) (a b : V)
    (e : A.claims ⊆ X) (h : good X s) :
    stable X (stepSize C) (attachOne Y U C A s a b) := by
  rw [attachOne]
  split
  · exact stable.pass e _ _ _
  exact stable.one e h.2 (by unfold stepSize;omega)
end
end R65.Supply.Road

/- TimeBoundQueue -/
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

variable {p : Frame g f H}


theorem tick_item (Y U : T → ℚ) (C : Dial) (a b v : V)
    (e : A.claims ⊆ X) (h : good X s) (j : ↥(strip g f Y U C s))
    (l : List ↥(strip g f Y U C s)) (ht : (j::l).length ≤ 2*X.card+1) :
    stable X (stepSize C) (onItem Y U C A s a b v j l) := by
  let d := drive g f Y U C s
  dsimp only [onItem]
  cases he : (shortcuts (drive g f Y U C s) U (Dispatch.radius C Y s.1.2) A v (j::l)).head? with
  | none =>
    have hh := sized Y U C h e (j:=j.val) ((visible_keys (j:=j)).trans h.1.2)
    have hr : fits X (resume s a b (d.dst j) l.length) := ⟨h,(Nat.le_succ _).trans ht⟩
    exact hh.snoc hr
  | some w =>
    obtain ⟨⟨o,i,t⟩,u⟩ := w
    have hw := (in_shortcuts.mp (List.mem_of_mem_head? he)).1
    rw [hw,List.length_append,List.length_cons] at ht
    exact stable.one e (by exact ⟨h,by omega⟩) (by unfold stepSize;omega)

theorem tick_resume (Y U : T → ℚ) (C : Dial) (a b v : V) (n : ℕ)
    (e : A.claims ⊆ X) (h : good X s) :
    stable X (stepSize C) (returnTo Y U C A s a b v n) := by
  let l := track g f Y U C s a b
  have h1 := card_le_card h.1.2
  have ht : l.length ≤ 2*X.card+1 := (track_bound ..).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ h1) _)
  have hh : (l.drop (l.length-n)).length ≤ 2*X.card+1 :=
    (List.drop_suffix ..).length_le.trans ht
  change stable X (stepSize C) (followOne Y U C A s a b v (l.drop (l.length-n)))
  generalize l.drop (l.length-n) = p at *
  cases p with
  | nil => exact ⟨e,Nat.zero_le _,fun _ h => nomatch h⟩
  | cons j t => exact tick_item Y U C a b v e h j t hh

theorem tick_push (Y U : T → ℚ) (C : Dial)
    (e : A.claims ⊆ X) (h : fits X i) :
    stable X (stepSize C) (push Y U C A i) := by
  rcases i with ⟨r,x,y⟩|⟨s,x,y⟩|⟨s,x,y,v,n⟩|M
  · exact tick_start Y U C x y e h
  · exact tick_leg Y U C x y e h
  · change good X s ∧ _ at h
    exact tick_resume Y U C x y v n e h.1
  change M.1 ⊆ X at h
  exact ⟨union_subset e (Subset.trans (filter_subset ..) h),Nat.zero_le _,fun _ h => nomatch h⟩

theorem stable.step (e : stable X n p) (Y U : T → ℚ) (C : Dial) :
    stable X (n+stepSize C) (next Y U C p) := by
  obtain ⟨A,l⟩ := p
  cases l with
  | nil => exact e.pad (Nat.le_add_right ..)
  | cons i l =>
    have h := tick_push Y U C (A:=A) e.1 (e.2.2 i List.mem_cons_self)
    have hh := h.extend (r:=l) (fun j h => e.2.2 j (List.mem_cons_of_mem _ h))
    exact hh.pad (by have he : l.length+1 ≤ n := e.2.1;omega)

theorem stable.steps (e : stable X n p) (Y U : T → ℚ) (C : Dial) (t : ℕ) :
    stable X (n+t*stepSize C) ((next Y U C)^[t] p) := by
  induction t with
  | zero => simpa only [Nat.zero_mul,Nat.add_zero,iterate_zero_apply]
  | succ t ih =>
    rw [iterate_succ_apply',Nat.succ_mul,← Nat.add_assoc]
    exact ih.step Y U C

end
end R65.Supply.Road

/- TimePhase -/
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

variable {p : Frame g f H}


def listed (C : Dial) (Y : T → ℚ) (X : Finset T) (j : Bucket.key X) :=
  let R := names Y X (Dispatch.labels C Y X.card X) j
  lineup C Y R.card R

omit [QCode T] in
theorem listed_ok (C : Dial) (Y : T → ℚ) (X : Finset T) (j : Bucket.key X) :
    bounded X (listed C Y X j) := by
  let R := names Y X (Dispatch.labels C Y X.card X) j
  have h : R ⊆ X := filter_subset ..
  have hu := aligned C Y R.card R
  exact ⟨hu.1.trans (card_le_card h), fun t ht =>
    ⟨(hu.2 t ht).1.trans h,(hu.2 t ht).2.trans h⟩⟩

theorem listed_layers (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (X : Finset T) (j : Bucket.key X) :
    decks g f Y U C X j=layers g f Y U C (listed C Y X j) := by
  dsimp only [decks]
  rw [R67.Net.Band.Desk.memo_at _ _ (mem_serial.mpr (mem_univ _)),compute_eq]
  rfl

def chosen (C : Dial) (Y : T → ℚ) (X : Finset T) (j : Option (Bucket.key X)) :=
  (j.map (listed C Y X)).getD []
omit [QCode T] in
theorem chosen_ok (C : Dial) (Y : T → ℚ) (X : Finset T) (j : Option (Bucket.key X)) :
    bounded X (chosen C Y X j) := by
  cases j with
  | none => exact ⟨Nat.zero_le _,fun _ h => nomatch h⟩
  | some _ => exact listed_ok ..

theorem chosen_fn (g : Net V E D) (f : T → Menu D) (Y U : T → ℚ) (C : Dial)
    (X : Finset T) (j : Option (Bucket.key X)) :
    how g f Y U C X j=runner g f Y U C (chosen C Y X j) := by
  cases j with
  | none => rfl
  | some j => rw [how,listed_layers];rfl

def permit (V : Type) [Fintype V] (C : Dial) (X : Finset T) :=
  1+overhead C X+overhead C X*((univ : Finset V).card+X.card)

omit [QCode V] [Fintype E] [QCode T] in
theorem allowed (A : Sale.Prefix g f H) (X : Finset T) :
    potential A X ≤ (univ : Finset V).card+X.card :=
  Nat.add_le_add (card_image_le.trans (card_le_card (subset_univ H)))
    (card_le_card sdiff_subset)

theorem admits (hy : ∀ i ∈ X,0 < Y i) (hc : Clean g f Y U C X)
    (A : Sale.Prefix g f H) (hA : A.claims ⊆ X)
    {v : V × V} (hv : g.walk univ v.1 v.2) :
    let e := depart (sendBy g f Y U C X) v A
    e.out.claims ⊆ X ∧ e.ticks ≤ permit V C X := by
  have hh := depart_ok (driver hy hc) A (pv:=v) hv
  exact ⟨hh.1.only.trans (union_subset hA Subset.rfl),
    (Nat.le_add_right ..).trans (hh.2.2.trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (allowed A X)) _))⟩

def issue (C : Dial) (X : Finset T) := firstBudget C X*clock C X.card+lengthBound C+1

theorem ticket_runs {w : Marker V T}
    (hm : marker g f Y U C bs=some w) (hb : bounded X bs)
    (hk : (ticket g f Y U C w).ticks ≤ firstBudget C X) :
    let A := beginAt g f {w.2.1}
    let e := redeem g f Y U C w.1 w.2 {w.2.1} A
    (∀ j ∈ unpack g f Y U C w.1 w.2,fits X j) ∧
    Runs Y U C A (unpack g f Y U C w.1 w.2) e.out (issue C X) := by
  rw [ticket_eq] at hk
  obtain ⟨h1,h2,h3,h4,h5⟩ := marker_kept hm hb.2
  have hw : good X w.1 := ⟨⟨h1,h2⟩,h4.trans hb.1,h3⟩
  let A := beginAt g f {w.2.1}
  have ht := sized Y U C hw (A:=A) (empty_subset _) (j:=w.2) h5
  have he := Executes.redeem (s:=w.1) (executes g f Y U C h3) w.2 A
  exact ⟨ht.2.2,he.more (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _) _)⟩

end
end R65.Supply.Road

/- TimeFirstCargo -/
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

variable {p : Frame g f H}


def delivery (e : Cargo E T) := (e.items,e.names)

theorem early {j : Bucket.key X} {w : Marker V T}
    (hy : ∀ i ∈ X, 0 < Y i)
    (he : marker g f Y U C (listed C Y X j)=some w) :
    (ticket g f Y U C w).ticks ≤ firstBudget C X := by
  have hm : (decks g f Y U C X j).first=some (ticket g f Y U C w) := by
    rw [listed_layers,marker_maps,he];rfl
  have ht := ((decks_ok g f U C hy j).trigger _ hm).2.2
  exact ht.trans (first_mono _ (filter_subset ..))

end
end R65.Supply.Road
