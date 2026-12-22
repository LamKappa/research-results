import RP.SF167.ActualSales
namespace Tempo
open R67 QCode
def bookData {E D : Type} (a : Market E D) :=
  (List.ofFn a.bid,List.ofFn a.mass)

instance marketCode {E D : Type} [QCode E] [QCode D] [Fintype D] : QCode (Market E D) where
  word a := word (a.stop,bookData a)
  sep := by
    intro x y he
    have hh := QCode.sep he
    obtain ⟨sx,n,b,v,h⟩ := x
    obtain ⟨sy,k,c,w,h'⟩ := y
    simp only [bookData,Prod.mk.injEq] at hh
    have hz := congrArg List.length hh.2.1
    rw [List.length_ofFn,List.length_ofFn] at hz
    subst k
    simp only [List.ofFn_inj] at hh
    obtain ⟨rfl,rfl,rfl⟩ := hh
    rfl


end Tempo
/-! Bids -/
namespace Tempo.Joint
open QCode
variable {I : Type} {A : I → Type} [∀ i,QCode (A i)]
    {m : I → Scale} {x : I → Word} {n : I → ℕ} {k : ∀ i,Fin (n i)}
    {l : ∀ i,List (A i)} {f : ∀ i,Fin (n i) → A i}

theorem Meter.positions (h : Meter m x n) :
    Ready m x (fun i => List.finRange (n i)) :=
  h.list.convert fun _ => (tag_fin _).symm

theorem Meter.ids (h : Meter m x n) :
    Ready m x (fun i => (Finset.univ : Finset (Fin (n i)))) :=
  h.positions.toSet.change fun _ => by ext;simp

theorem Meter.ofFn (h : Meter m x n) (hf : CanCall m x f) :
    Ready m x (fun i => List.ofFn (f i)) :=
  (h.positions.map f fun r a ha _ => hf r a ha).change fun _ => List.ofFn_eq_map.symm

theorem Ready.ofFn {f : ∀ i,Fin (n i) → A i}
    (hl : Ready m x (fun i => List.ofFn (f i))) : CanCall m x f := by
  intro J j y r k hk
  exact ((hl.via r).getOpt hk.value).unwrap fun i => by
    rw [List.getElem?_ofFn,dite_eq_left (k i).isLt]

theorem Meter.ofList {l : ∀ i,List (A i)} (h : Ready m x l) (e : ∀ i,(l i).length=n i) :
    Meter m x n :=
  h.count.change e
end Tempo.Joint
namespace Tempo.Joint
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Parcel R67.Net R67.Parcel.Bucket R67.Parcel.Dispatch
variable {C : Dial} {U Y : ∀ i,Prices (D i)} {Z : ∀ i,Finset (V i × V i)}
    {R : ∀ i,Finset (D i)} {M L B : ∀ i,Finset (Mask (D i))} {i₀ : ∀ i,Mask (D i)}
    {f : ∀ i,Mask (D i) → Pouch (D i)} {q₀ : ∀ i,Probe (D i)}
    {z : ∀ i,Stock (E i) (D i)} {u : ∀ i,ListOf (D i)}
    {b₀ b₁ : ∀ i,Bid (E i) (D i)} {c : I → ℚ}
open R67.Orders
omit [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)] [∀ i,Fintype (E i)]
variable {book : ∀ i,Market (E i) (D i)}

theorem Ready.register (hb : Ready m x book) :
    Ready m x (fun i => ((book i).stop,bookData (book i))) := hb

theorem Ready.fields (hb : Ready m x book) :
    Ready m x (fun i => bookData (book i)) := hb.register.proj2

theorem Ready.papers (hb : Ready m x book) :
    Meter m x (fun i => (book i).count) :=
  Meter.ofList hb.fields.proj1 fun _ => List.length_ofFn

theorem Ready.bidAt (hb : Ready m x book) :
    CanCall m x (fun i => (book i).bid) := hb.fields.proj1.ofFn

theorem Ready.massAt (hb : Ready m x book) :
    CanCall m x (fun i => (book i).mass) := hb.fields.proj2.ofFn

theorem Ready.bindBook (hs : Ready m x (fun i => (book i).stop))
    (hl : Ready m x (fun i => bookData (book i))) :
    Ready m x book := hs.zip hl

theorem Ready.salesBook {xs : ∀ i,List (Pricing.Order (E i) (D i))} {n : I → ℕ}
    (hl : Ready m x xs) (hn : Ready m x n) (P : ∀ i,Finset (E i)) :
    Ready m x (fun i => bookData (Pricing.book (P i) (xs i) (n i))) := by
  apply Ready.zip
  · apply hl.count.ofFn
    intro J j y r k hk
    exact ((hl.via r).get hk).orderFields.proj1
  exact hl.count.ofFn fun ⦃_ _ _⦄ r _ _ =>
    ((Ready.fixed _ _ (1:ℚ)).div hn.coe).via r

theorem emptyBook (m : I → Scale) (x : I → Word) (E D : I → Type)
    [∀ i,QCode (E i)] [∀ i,QCode (D i)] [∀ i,Fintype (D i)] :
    Ready m x (fun i => bookData (Pricing.book (D:=D i) (∅ : Finset (E i)) [] 1)) :=
  (Ready.nil m x (fun i => Pricing.Order (E i) (D i))).salesBook (Ready.fixed _ _ 1) _
end Tempo.Joint


namespace Tempo.Joint
open scoped Classical
noncomputable section
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a c : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}
open R67.Parcel


theorem Public.shop (hh : Public m x g P h) (M : Setup) (T : Price.Atlas)
    (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i))
    (ha : ∀ i,((g i).labels (P i) (h i)).Nonempty) :
    Accessible m x (fun i => Pricing.desk (g i) (P i) (h i) (ha i))
      (fun i => M.propose T (hp i) (ha i)) := by
  let : ∀ i,Nonempty (D i) := fun i => resident (hp i) (ha i)
  have hd := Public.namesAvailable hh.graph
  refine ⟨hh.labels,?_,?_,?_⟩
  · intro J j y r u hu
    exact (hh.via r).preferred hu
  · intro J j y r u hu
    exact (hh.via r).test (fun t => ha (j t)) M (hd.via r) hu (fun _ => hp _)
  intro J j y r u hu
  exact (hh.via r).level T (fun _ => hp _) hu (hd.via r)
end
end Tempo.Joint
