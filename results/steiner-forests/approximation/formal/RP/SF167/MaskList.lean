import RP.SF167.CyclePaths
namespace R67.Cycles
open Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype D] [DecidableEq D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P Q : Finset E} {x y z u : V} {i j k : Mask D}


variable {s : Chart V D} {a : Link V D} {l : List (Link V D)}
def paths (g : Net V E D) (P Q : Finset E) (s : Chart V D) :=
  ∀ v,Path g P Q (s v).1 v (s v).2

theorem marked (hs : paths g P Q s) (ha : a∈links g P Q) :
    Path g P Q (s a.1).1 (s a.2.1).1 (mark s a) :=
  ((hs a.1).join (certified ha)).close (hs a.2.1)

theorem extending (hs : paths g P Q s) (ha : a∈ links g P Q) :
    paths g P Q (combine a s) := by
  intro x
  unfold combine
  split
  next he =>
    have hx := hs x
    rw [he] at hx
    exact (marked hs ha).join hx
  exact hs x

theorem maintained (hl : ∀ a∈l,a∈links g P Q) : paths g P Q (scan l) := by
  induction l with
  | nil => exact unmarked g P Q
  | cons a l ih => exact extending (ih fun _ h => hl _ (List.mem_cons_of_mem _ h)) (hl _ List.mem_cons_self)

omit [Fintype D] [DecidableEq D] in
theorem consistent (ha : a∈l) : (scan l a.1).1 = (scan l a.2.1).1 := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    change (combine b (scan l) _).1=(combine b (scan l) _).1
    rcases List.mem_cons.mp ha with h|h
    · subst b
      unfold combine
      rw [ite_eq_left rfl]
      split <;> rfl
    have he := ih h
    unfold combine
    rw [he]
    split
    · rfl
    exact he

variable [QCode V] [QCode D]
theorem represented (hi : i∈masks g P Q) : g.realizes P Q i := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  have h₀ := maintained (g:=g) (P:=P) (Q:=Q) (l:=(links g P Q).serial)
    fun _ h => mem_serial.mp h
  have h₁ := marked h₀ ha
  rw [consistent (mem_serial.mpr ha)] at h₁
  exact h₁.real

def reduced (g : Net V E D) (P Q : Finset E) (S : Finset (Mask D)) : Bid E D :=
  ⟨Q,masks g P Q,S⟩
theorem no_response (S : Finset (Mask D))
    (he : ¬(reduced g P Q S).seen i) :
    ∃ c,g.closed P c ∧ g.closed Q c ∧ g.sig c=i := by
  let s := scan (links g P Q).serial
  let c := fun v => -pair i (s v).2
  have hh (a) (ha : a ∈ links g P Q) : c a.1 - c a.2.1 = pair i a.2.2 := by
    have hx : pair i (mark s a)=0 := by
      exact Classical.byContradiction fun hn => he ⟨_,mem_image_of_mem _ ha,hn⟩
    rw [mark,minus,plus,sub_eq_zero] at hx
    unfold c
    rw [←hx]
    ring
  have hc : g.closed (P∪Q) c := by
    intro e he
    have hj := hh _ (mem_union_left _ (mem_image_of_mem _ he))
    apply sub_eq_zero.mp
    simpa [pair] using hj
  refine ⟨c,(g.closed_union.mp hc).1,(g.closed_union.mp hc).2,?_⟩
  funext d
  have hx := hh _ (mem_union_right _ (mem_image_of_mem _ (mem_univ d)))
  exact hx.trans (Port.at_name i d)

theorem same_test (g : Net V E D) (P Q : Finset E) (S : Finset (Mask D)) (i : Mask D) :
    (reduced g P Q S).seen i ↔ ¬ ∃ c,g.closed P c ∧ g.closed Q c ∧ g.sig c=i := by
  constructor
  · rintro ⟨k,hk,hn⟩ ⟨c,hp,hq,rfl⟩
    exact hn (g.mask_orthogonal (represented hk) hp hq)
  exact fun h => Classical.byContradiction fun hn => h (no_response S hn)

theorem covers {b : Bid E D} (hb : Bid.certified g P b) :
    Bid.certified g P (reduced g P b.buy b.claim) := by
  refine ⟨fun _ h => represented h,?_⟩
  intro i hi he
  obtain ⟨c,hp,hq,hs⟩ := no_response b.claim (Bid.eval_zero.mp he)
  apply hb.2 i hi
  apply Bid.eval_zero.mpr
  rintro ⟨m,hm,hn⟩
  exact hn (hs ▸ g.mask_orthogonal (hb.1 m hm) hp hq)

theorem masks_short (g : Net V E D) (P Q : Finset E) :
    (masks g P Q).card ≤ (P∪Q).card+Fintype.card D := by
  apply card_image_le.trans
  unfold links
  exact (card_union_le ..).trans (Nat.add_le_add card_image_le (card_image_le.trans
    (card_univ (α:=D)).le))

end
end R67.Cycles
