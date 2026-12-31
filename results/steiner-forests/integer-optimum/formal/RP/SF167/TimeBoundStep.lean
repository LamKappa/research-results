import RP.SF167.TimeAdvance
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


def bounded (X : Finset T) (bs : Boxes T) :=
  bs.length ≤ X.card ∧ Inside X bs
def good (X : Finset T) (s : Stamp T) :=
  (s.1.1 ⊆ X ∧ s.1.2 ⊆ X) ∧ bounded X s.2

def fits (X : Finset T) : Job V T → Prop
  | .inl (bs,_,_) => bounded X bs
  | .inr (.inl (s,_,_)) => good X s
  | .inr (.inr (.inl (s,_,_,_,n))) => good X s ∧ n ≤ 2*X.card+1
  | .inr (.inr (.inr S)) => S ⊆ X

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
end Tempo.Road
