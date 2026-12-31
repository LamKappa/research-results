import RP.SF167.TimeOrders
namespace Tempo
variable {I : Type} {A : I → Type} [∀ i,QCode (A i)]
    {m : Scale} {x : I → Word} {p : I → Prop} {a : ∀ i,A i}
theorem Judge.branch (h : Judge m x p)
    (yes : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      (∀ i,p (j i)) → Ready m y (fun i => a (j i)))
    (no : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      (∀ i,¬p (j i)) → Ready m y (fun i => a (j i))) :
    Ready m x a :=
  h.cases (yes (j:=Subtype.val) (Fast.self ..) fun i => i.property)
    (no (j:=Subtype.val) (Fast.self ..) fun i => i.property)
theorem Ready.negate {c : I → ℚ} (hc : Ready m x c) :
    Ready m x (fun i => -c i) :=
  ((Ready.fixed _ _ (0:ℚ)).subRat hc).change fun _ => zero_sub _
end Tempo

namespace Tempo
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
open R67.Parcel R67.Parcel.Dispatch R67.Net.Band
variable {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Pouch (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}
open R67.Net Bucket

open Road
variable {bs : ∀ i, Boxes (T i)} {Z : ∀ i,Finset (V i × V i)} {v : ∀ i,V i × V i}
    {keyOf : ∀ i,Bucket.key (M i)} {opt : ∀ i,Option (Bucket.key (M i))}
variable {A A' : ∀ i,Parcel.Prefix (g i) (f i) (S i)} {G : I → Type}
    [∀ i,QCode (G i)] {dev : ∀ i,Parcel.Device (V i) (T i) (G i)} {l : ∀ i,List (G i)}
    {cut : ∀ i,Dispatch.Cut (G i) × V i} {w : ∀ i,G i}

variable {s : ∀ i,Road.Stamp (T i)} {u : ∀ i,V i} {num : I → ℕ} {C : Dial}
    {job : ∀ i,Job (V i) (T i)} {bag : ∀ i,List (Job (V i) (T i))}
    {item : ∀ i,Spec (V i) (T i)} {z : ∀ i,Frame (g i) (f i) (S i)}


variable {w₀ : ∀ i,Train (g i) (f i)}

omit [(i : I) → QCode (D i)] [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.wagon (h : Ready m x w₀) :
    Ready m x (fun i => (w₀ i).data) := h

omit [(i : I) → QCode (D i)] [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.stock (h : Ready m x w₀) :
    Ready m x (fun i => (w₀ i).stock) := h.wagon.proj2.proj2

omit [(i : I) → QCode (D i)] [(i : I) → DecidableEq (V i)] [(i : I) → DecidableEq (D i)] [(i : I) → Fintype (V i)] [(i : I) → Fintype (E i)] [(i : I) → Fintype (D i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.train (hz : Ready m x Z) (hs : Ready m x S) (hw : Ready m x A) :
    Ready m x (fun i => (⟨Z i,S i,A i⟩:Train (g i) (f i))) :=
  hz.zip (hs.zip hw)

omit [(i : I) → DecidableEq (D i)] [(i : I) → DecidableEq (T i)] in
theorem Given.fleet (hg : Given m x g) (f : ∀ i,T i → Pouch (D i)) (hm : Ready m x M) :
    Capped m x (fun i (w : Train (g i) (f i)) => Train.Sound (M i) w) :=
  ((Capped.field (hg.points.universeProd hg.points)).pair ((Capped.field hg.points).pair
    ((Capped.field hg.edges).pair hm.subsets))).ofCode (f:=fun _ => Train.data)
      (fun _ _ => rfl) (fun _ _ h => ⟨trivial,trivial,trivial,h.2⟩)

namespace Lane
variable (h : Lane m x g f Y U C) (hm : Ready m x M)
include h hm

theorem highest (hz : Ready m x Z) (he : ∀ i,(Z i).Nonempty) :
    Ready m x (fun i => Dispatch.highest
      (Dispatch.weight (g i) (f i) (Y i) (U i) C (M i)) (Z i) (he i)) := by
  have hv := h.graph.weight h.pouch h.rates h.prizes C hm
  apply hz.serial.cheapest _ (hz.serial.head fun i => by simp [(he i).ne_empty])
  exact fun ⦃_ _ _⦄ r v ht => (hv r v ht).negate

theorem turn (hy : ∀ i,∀ t ∈ M i,0 < Y i t)
    (hc : ∀ i,Clean (g i) (f i) (Y i) (U i) C (M i))
    (hw : Ready m x w₀) (hh : ∀ i,Train.Sound (M i) (w₀ i)) :
    Ready m x (fun i => Train.turn (Y i) (U i) C (M i) (w₀ i)) := by
  have hl : Ready m x (fun i => (w₀ i).left) := hw.wagon.proj1
  have hr : Ready m x (fun i => (w₀ i).roots) := hw.wagon.proj2.proj1
  apply hl.inhabited.branch
  · intro J j y r he
    have h₁ := h.via r
    have ht := hw.via r
    have ha := hl.via r
    have hb := hr.via r
    have hv := h₁.highest (hm.via r) ha he
    have hd := h₁.departure (hm.via r) hb ht.stock (fun i => (hh _).2) hv
      (fun i => (hh (j i)).1 _ (highest_ok _ _ (he i)).1)
      (fun _ => hy _) (fun _ => hc _)
    exact ((ha.erase hv).train (hv.proj1.insert hb) hd).change
      fun i => by rw [Train.turn,dite_eq_left (he i)]
  exact fun r he => (hw.via r).change fun i => by rw [Train.turn,dite_eq_right (he i)]

theorem delivery (hy : ∀ i,∀ t ∈ M i,0 < Y i t)
    (hc : ∀ i,Clean (g i) (f i) (Y i) (U i) C (M i))
    (hz : Ready m x Z) (hj : ∀ i,Supplied (g i) univ (Z i)) :
    Ready m x (fun i => Road.delivery (Dispatch.loads (g i) (f i) (Y i) (U i) C (M i) (Z i))) := by
  have hw : Ready m x (fun i => Train.zero (g i) (f i) (Z i)) :=
    hz.train (Ready.vac m x V) (Ready.beginHere _ _ _ _ _)
  have hu := (h.graph.fleet f hm).cycle (f:=fun i => Train.turn (Y i) (U i) C (M i))
    hz.amount hw (fun i k _ => Train.turns (hy i) (hc i) ⟨hj i,empty_subset _⟩ k)
    (fun r _ he hh => (h.via r).turn (hm.via r) (fun _ => hy _) (fun _ => hc _) he hh)
  exact hu.stock.witness.change fun _ => Train.loaded ..

end Lane
end Tempo
