import RP.SF167.TimeBoundStep
namespace Tempo.Road
open R67 R67.Net R67.Net.Band R67.Parcel R67.Parcel.Bucket R67.Parcel.Dispatch Finset
variable {V E D T : Type} [Fintype V] [DecidableEq V] [QCode V]
    [Fintype E] [DecidableEq E] [DecidableEq T] [QCode T]
    {g : Net V E D} {f : T → Pouch D}
    {X S L : Finset T} {Y U : T → ℚ} {q : V → V → ℚ}
    {C : Dial} {d : Chart} {m : Scale}

noncomputable section
open scoped Classical


variable {bs : Boxes T} {z : Finset T × Finset T}

variable {H : Finset V} {A A' : Parcel.Prefix g f H} {s : Stamp T}
    {a b v : V} {n N : ℕ} {l : List (V × V)}

variable {A'' : Parcel.Prefix g f H} {i : Job V T} {t r : List (Job V T)} {k h : ℕ}
open Function

variable {p : Frame g f H}


theorem tick_item (Y U : T → ℚ) (C : Dial) (a b v : V)
    (e : A.claims ⊆ X) (h : good X s) (j : ↥(strip g f Y U C s))
    (l : List ↥(strip g f Y U C s)) (ht : (j::l).length ≤ 2*X.card+1) :
    stable X (stepSize C) (onItem Y U C A s a b v j l) := by
  let d := drive g f Y U C s
  dsimp only [onItem]
  cases he : (shortcuts (drive g f Y U C s) U (radius C Y s.1.2) A v (j::l)).head? with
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
  change M ⊆ X at h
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
end Tempo.Road
