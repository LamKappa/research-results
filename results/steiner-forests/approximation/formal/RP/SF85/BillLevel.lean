import RP.SF85.Bundle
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

variable {W₁ W₂ W₃ : Finset (V × V)} {z₀ : V × V} {h₀ : Ruler g q}

variable {p₀ : V → V → ℚ} {S₀ : Finset I}
   {l₀ : Level S₀ tax h} {cap : ℕ}


inductive PathBill (g : Net V E D) (a : I → Pouch D) (S : Finset I)
    (q : V → V → ℚ) (u tax : I → ℚ) (b : ℚ) (cap : ℕ) :
    V → V → Finset I → ℚ → Prop
  | plain {x y : V} (h : g.walk univ x y) :
    PathBill g a S q u tax b cap x y ∅ (q x y)
  | unit {x y : V} {A : Finset I} {c : ℚ} (h : Bundle g a S q b cap x y A c) :
    PathBill g a S q u tax b cap x y A (c+discount u tax A)
  | join {x y z : V} {A B : Finset I} {c d : ℚ}
      (f : PathBill g a S q u tax b cap x y A c) (g' : PathBill g a S q u tax b cap y z B d)
      (hd : Disjoint A B) : PathBill g a S q u tax b cap x z (A ∪ B) (c+d)
  | raise {x y : V} {A : Finset I} {c d : ℚ}
      (f : PathBill g a S q u tax b cap x y A c) (hd : c ≤ d) :
      PathBill g a S q u tax b cap x y A d

theorem PathBill.make (hl : PathBill g a S q u tax b cap x y A c)
    (hq : Ruler g q) (ha : ∀ v w,g.walk univ v w → jointPrice g p₀ h v w ≤ q v w)
    (hn : 4*(cap*Sweep.width)+1 ≤ n)
    (hgreen : green g a S p₀ h b cap n u) (htax : ∀ i ∈ S,0 ≤ tax i) :
    BidsAt g a (machine g a S p₀ h b cap n u tax) q b x y A c := by
  induction hl with
  | plain h => exact (ChainBid.direct h).up le_rfl
  | unit h =>
    obtain ⟨_,he,hh⟩ := h.lane hq ha hn hgreen htax
    exact (hh.show_bid hq).up he
  | join _ _ hd ih ik =>
    obtain ⟨_,hc,hc'⟩ := ih
    obtain ⟨_,hd',ht⟩ := ik
    exact (hc'.glue ht hq hd).more (add_le_add hc hd')
  | raise _ he ih => exact ih.more he

structure Promotes (g : Net V E D) (a : I → Pouch D) (S : Finset I)
    (q q' : V → V → ℚ) (u tax : I → ℚ) (b : ℚ) (cap : ℕ) : Prop where
  prior : Ruler g q
  next : Ruler g q'
  lower : ∀ x y A c,PathBill g a S q u tax b cap x y A c → q' x y ≤ c+4*b

namespace Level
variable (l : Level S tax h)

theorem speaks (hn : 1 ≤ n) (g : Net V E D) (a : I → Pouch D) (b : ℚ) (cap : ℕ)
    (u tax : I → ℚ) (ha : ∀ v w,g.walk univ v w → jointPrice g p₀ h v w ≤ q v w) :
    Speaks g (machine g a S p₀ h b cap n u tax) S q := by
  constructor
  · intro j
    exact (in_pieces.mp j.property).1
  intro x y hw
  obtain ⟨d,hd,he⟩ := ordinary_in (q:=p₀) (a:=a) (S:=S) (b:=b) (h:=h) cap hn hw
  exact ⟨⟨(x,y,∅,d),he⟩,rfl,rfl,rfl,by
    simpa [machine,device] using hd.trans (ha x y hw)⟩

theorem extend (hq : Ruler g q) (ha : ∀ v w,g.walk univ v w → jointPrice g p₀ h v w ≤ q v w)
    (hl : 4*(l.width*Sweep.width)+1 ≤ l.legs)
    (hgreen : green g a S p₀ h l.radius l.width l.legs u) :
    ∃ q',Promotes g a S q q' u tax l.radius l.width ∧
      ∀ v w,g.walk univ v w → jointPrice g (l.cost g a p₀ u) (4*l.radius) v w ≤ q' v w := by
  let dev := machine g a S p₀ h l.radius l.width l.legs u tax
  have hs : Speaks g dev S q := speaks l.positive g a l.radius l.width u tax ha
  refine ⟨extendedPrice a dev l.radius hq,
    ⟨hq,extended_ok a dev l.nonnegative hq,?_⟩,fun _ _ hw => hs.mapped a l.mem hq _ hw⟩
  exact fun _ _ _ _ hb => (min_le_right ..).trans
    (add_le_add (BidsAt.floor (hb.make hq ha hl hgreen
      (fun _ hi => l.base.trans (l.full _ hi))) hq) le_rfl)
end Level

end
end R85.Parcel

