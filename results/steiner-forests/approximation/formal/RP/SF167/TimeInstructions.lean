import RP.SF167.TimeDropCheck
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


abbrev StartJob (V T : Type) := Boxes T × V × V
abbrev JoinJob (V T : Type) := Stamp T × V × V
abbrev ContinueJob (V T : Type) := Stamp T × V × V × V × ℕ
abbrev Job (V T : Type) :=
  StartJob V T ⊕ JoinJob V T ⊕ ContinueJob V T ⊕ Finset T

def send (bs : Boxes T) (a b : V) : Job V T := .inl (bs,a,b)
def link (s : Stamp T) (x : V × V) : Job V T := .inr (.inl (s,x))
def resume (s : Stamp T) (a b v : V) (n : ℕ) : Job V T := .inr (.inr (.inl (s,a,b,v,n)))
def mark (V : Type) (Z : Finset T) : Job V T := .inr (.inr (.inr Z))

def strip (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial) (s : Stamp T) :=
  primitive g f Y C s.1.1 s.1.2 (quotes g f Y U C s.2)
def drive (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial) (s : Stamp T) :=
  device (strip g f Y U C s) U (allowanceRate Y)
def track (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial)
    (s : Stamp T) (a b : V) :=
  result (drive g f Y U C s) (window C) (2*s.1.2.card+1) a b

def legs (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial)
    (s : Stamp T) (j : Spec V T) :=
  (pointer g f (quotes g f Y U C s.2) (top C Y s.1.1) (radius C Y s.1.2)
    (lengthBound C) j.1 j.2.1 j.2.2.1 j.2.2.2).2
def unpack (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial)
    (s : Stamp T) (j : Spec V T) : List (Job V T) :=
  (legs g f Y U C s j).map (link s) ++ [mark V j.2.2.1]

theorem track_bound (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial)
    (s : Stamp T) (a b : V) :
    (track g f Y U C s a b).length ≤ 2*s.1.2.card+1 := route_size ..

omit [QCode V] [DecidableEq E] in
theorem script_bound {u : Desk.Plan V} {X : Finset V}
    (h : u ∈ Desk.scripts g univ q n X) : u.2.length ≤ n := by
  induction n generalizing X u with
  | zero => rw [Desk.scripts,mem_singleton] at h;rw [h];rfl
  | succ n ih =>
    rw [Desk.scripts,mem_insert,mem_biUnion] at h
    rcases h with rfl|⟨x,_,h⟩
    · exact Nat.zero_le _
    split at h
    next =>
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact Nat.succ_le_succ (ih hy)
    contradiction

theorem legs_bound (g : Net V E D) (f : T → Pouch D) (Y U : T → ℚ) (C : Dial)
    (s : Stamp T) (j : Spec V T) :
    (legs g f Y U C s j).length ≤ lengthBound C := by
  unfold legs pointer
  generalize h : List.head? _ = o
  cases o with
  | none => exact Nat.zero_le _
  | some d =>
    have hh := (mem_filter.mp (mem_serial.mp (List.mem_of_mem_head? h))).1
    exact script_bound hh

theorem visible_keys {j : ↥(strip g f Y U C s)} :
    j.val.2.2.1 ⊆ s.1.2 :=
  (in_pieces.mp j.property).1
end
end Tempo.Road
