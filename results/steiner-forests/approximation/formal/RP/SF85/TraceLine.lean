import RP.SF85.Ruler
namespace R85.Parcel
noncomputable section
open Finset
open scoped Classical
variable {V E D I J : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [DecidableEq I]
    {g : Net V E D} {a : I → Pouch D} {R L S K A B T : Finset I}
    {x y z v w e f : V} {i : I} {j : J}
    {u tax : I → ℚ} {b c h r s t d : ℚ} {m n k : ℕ}
    {X Y W : Finset V} [Fintype E]
    {q q' : V → V → ℚ} {dev : Device V I J}
open Net.Band


inductive ChainBid (g : Net V E D) (a : I → Pouch D) (dev : Device V I J)
    (q : V → V → ℚ) (b : ℚ) : V → V → Finset I → ℚ → Prop
  | direct {x y : V} (h : g.walk univ x y) : ChainBid g a dev q b x y ∅ (q x y)
  | cons {x y z w : V} {A T : Finset I} {c d : ℚ}
      (h : g.walk univ x y) (unit : Lane g a dev b y z A c) (hd : Disjoint A T)
      (tail : ChainBid g a dev q b z w T d) : ChainBid g a dev q b x w (A ∪ T) (q x y+c+d)

def BidsAt (g : Net V E D) (a : I → Pouch D) (dev : Device V I J)
    (q : V → V → ℚ) (b : ℚ) (x y : V) (A : Finset I) (c : ℚ) :=
  ∃ d ≤ c,ChainBid g a dev q b x y A d

theorem ChainBid.nonnegative (l : ChainBid g a dev q b x y A c) (hq : Ruler g q) : 0 ≤ c := by
  induction l with
  | direct => exact hq.nn ..
  | cons _ he _ _ ih => exact add_nonneg (add_nonneg (hq.nn ..) he.cost) ih

omit [Fintype V] [DecidableEq V] in
theorem ChainBid.link (l : ChainBid g a dev q b x y A c) : g.walk univ x y := by
  induction l with
  | direct he => exact he
  | cons h he _ _ ih => exact g.walk_trans h (g.walk_trans he.link ih)

omit [Fintype V] [DecidableEq V] in
theorem ChainBid.up (l : ChainBid g a dev q b x y A c) (hle : c ≤ d) :
    BidsAt g a dev q b x y A d := ⟨c,hle,l⟩
omit [Fintype V] [DecidableEq V] in
theorem BidsAt.more (l : BidsAt g a dev q b x y A c) (hle : c ≤ d) :
    BidsAt g a dev q b x y A d := l.elim fun _ h => ⟨_,h.1.trans hle,h.2⟩

theorem ChainBid.start (l : ChainBid g a dev q b y z A c) (hq : Ruler g q)
    (h : g.walk univ x y) : BidsAt g a dev q b x z A (q x y+c) := by
  cases l with
  | direct h' => exact (ChainBid.direct (g.walk_trans h h')).up (hq.triangle h h')
  | cons h' hu hd r =>
    exact (ChainBid.cons (g.walk_trans h h') hu hd r).up (by linarith only [hq.triangle h h'])

theorem ChainBid.glue (l : ChainBid g a dev q b x y A c)
    (r : ChainBid g a dev q b y z T d) (hq : Ruler g q) (hd : Disjoint A T) :
    BidsAt g a dev q b x z (A ∪ T) (c+d) := by
  induction l with
  | direct h => rw [empty_union]; exact r.start hq h
  | cons h hu hg _ ih =>
    obtain ⟨h1,h2⟩ := disjoint_union_left.mp hd
    obtain ⟨_,he,h0⟩ := ih r h2
    rw [union_assoc]
    exact (ChainBid.cons h hu (disjoint_union_right.mpr ⟨hg,h1⟩) h0).up
      (by linarith only [he])

theorem Lane.show_bid (l : Lane g a dev b x y A c) (hq : Ruler g q) :
    ChainBid g a dev q b x y A c := by
  have h := ChainBid.cons (g.walk_self univ x) l (disjoint_empty_right _)
    (ChainBid.direct (q:=q) (g.walk_self univ y))
  simpa only [union_empty,hq.free,zero_add,add_zero] using h

theorem ChainBid.flip (l : ChainBid g a dev q b x y A c) (hq : Ruler g q) :
    BidsAt g a dev q b y x A c := by
  induction l with
  | direct h => exact (ChainBid.direct (g.walk_symm h)).up (hq.swap h).ge
  | @cons x y z v H T c t h hu hd r ih =>
    obtain ⟨s,hs,hh⟩ := ih
    obtain ⟨d,he,he'⟩ := hh.glue (hu.flip.show_bid hq) hq hd.symm
    rw [union_comm] at he'
    obtain ⟨m,hm,hm'⟩ := he'.glue (ChainBid.direct (g.walk_symm h)) hq (disjoint_empty_right _)
    rw [union_empty] at hm'
    exact hm'.up (by linarith only [hs,he,hm,hq.swap h])

end
end R85.Parcel

