import RP.SF167.FlowExec
namespace Tempo.Joint
open QCode Finset R67
open scoped Classical
noncomputable section
variable {I J : Type} {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
open R67.Price
variable {A : I → Type} [∀ i,QCode (A i)] [∀ i,DecidableEq (A i)]
    {M : ∀ i,Board (A i)} {u v : ∀ i,A i} {S : ∀ i,Finset (A i)}
    {p h : I → Bool} {s f : I → ℚ}


section
variable {B : Type} [QCode B]
theorem Ready.priceTree (hs : Ready m x s) (hf : Ready m x f) (k : Table) (g : Cell → B) :
    Ready m x (fun i => g (k.lookup (s i) (f i))) := by
  induction k with
  | leaf c => exact Ready.fixed m x (g c)
  | price q l r hl hr =>
    exact (((hs.ratLe (Ready.fixed _ _ q)).ite hl hr)).change fun i => by
      rw [Table.lookup];split <;> rfl
  | fraction q l r hl hr =>
    exact (((hf.ratLe (Ready.fixed _ _ q)).ite hl hr)).change fun i => by
      rw [Table.lookup];split <;> rfl

theorem Ready.priceLookup (T : Atlas) (hp : Ready m x p)
    (hs : Ready m x s) (hf : Ready m x f) (hh : Ready m x h) (g : Cell → B) :
    Ready m x (fun i => g (Price.read T (chooseKind (p i) (s i) (h i)) (s i) (f i))) := by
  have hr (k : Kind) := hs.priceTree hf (T k).tree g
  have hl := hs.ratLt (Ready.fixed _ _ R67.r)
  have hx := hs.ratLt (Ready.fixed _ _ Price.R)
  exact (hp.flag.ite (hl.ite (hr .priority) (hr .capPri))
    (hl.ite (hr .ordinary) (hx.ite (hh.flag.ite (hr .alerted) (hr .quiet))
      (hr .capOrd)))).change fun i => by
        unfold chooseKind
        split_ifs <;> rfl
end

structure Priced (m : I → Scale) (x : I → Word) (M : ∀ i,Board (A i)) : Prop where
  rows : Ready m x (fun i => (M i).rows)
  eligible : Ready m x (fun i => (M i).eligible)
  mass : CanCall m x (fun i => (M i).y)
  cost : CanCall m x (fun i => (M i).s)
  pref : CanCall m x (fun i => (M i).pref)
  part : CanCall m x (fun i => (M i).f)
  arc : ∀ ⦃J : Type⦄ ⦃j : J → I⦄ ⦃y : J → Word⦄,Refines m x y j →
    ∀ u v : ∀ t,A (j t),Ready (m ∘ j) y u → Ready (m ∘ j) y v →
    Judge (m ∘ j) y (fun t => (M (j t)).arc (u t) (v t))
  notice : ∀ ⦃J : Type⦄ ⦃j : J → I⦄ ⦃y : J → Word⦄,Refines m x y j →
    ∀ u v : ∀ t,A (j t),Ready (m ∘ j) y u → Ready (m ∘ j) y v →
    Judge (m ∘ j) y (fun t => (M (j t)).notice (u t) (v t))

namespace Priced
variable (H : Priced m x M)
include H
omit [(i : I) → DecidableEq (A i)] in
theorem via (r : Refines m x y j) : Priced (m ∘ j) y (fun i => M (j i)) :=
  ⟨H.rows.via r,H.eligible.via r,H.mass.via r,H.cost.via r,H.pref.via r,H.part.via r,
   fun ⦃_ _ _⦄ t => H.arc (r.comp t),fun ⦃_ _ _⦄ t => H.notice (r.comp t)⟩

omit [(i : I) → DecidableEq (A i)] in
theorem base (T : Atlas) (hu : Ready m x u) {B : Type} [QCode B] (g : Base → B) :
    Ready m x (fun i => g ((M i).base T (u i))) :=
  Ready.priceLookup T (H.pref.atValue hu) (H.cost.atValue hu) (H.part.atValue hu)
    (Ready.fixed _ _ false) (fun c => g c.tariff)

theorem weights (T : Atlas) (hu : Ready m x u) :
    Ready m x (fun i => (M i).leftPrice T (u i)) ∧
    Ready m x (fun i => (M i).rightCost T (u i)) := by
  have he := hu.setMem H.eligible
  have ht := H.base T hu Base.tax
  have hw := H.mass.atValue hu
  exact ⟨((H.base T hu Base.g).add ht).mul hw,
    (he.ite ht (H.base T hu Base.missing)).mul hw⟩
theorem graph : SupportGraph m x (fun i => (M i).edges) := by
  refine ⟨H.rows.members.pairSpace (Ready.fixed _ _ (univ : Finset Bool)),?_⟩
  intro J j y r u v hu hv
  exact (hu.proj2.eq (Ready.fixed _ _ false)).and
    (hv.proj2.flag.and (H.arc r _ _ hu.proj1.coerce hv.proj1.coerce))

theorem choose (T : Atlas) : Ready m x (fun i => (M i).choose T) := by
  have hw : Ready m x (fun i => (M i).weights T) := by
    apply H.graph.vertices.table
    intro J j y r u hu
    obtain ⟨h₁,h₂⟩ := (H.via r).weights T hu.proj1.coerce
    exact hu.proj2.flag.ite h₂.negate
      ((hu.proj1.coerce.setMem (H.eligible.via r)).ite h₁ (Ready.fixed _ _ 0))
  have hz := H.graph.execute hw
  have ha := hz.keep (fun _ p => p.2=false) (fun _ _ hu _ => hu.proj2.eq (Ready.fixed _ _ false))
  exact ((ha.image (fun _ p => p.1.val) (fun _ _ hp _ => hp.proj1.coerce)).inter
    H.eligible).change fun i => (M i).intended T
end Priced

end
end Tempo.Joint
