import RP.SF165.Supply.Batch

/-! A single current replacement name can be chosen using the in-force
requests. Its history is not used to reconstruct the preceding offers. -/
namespace R65.Supply.Pins
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize pack_pos prec prec_pos prec_eq ε p p_pos Setup Menu
open R67.Era (word sumOver sums nonnegative_sum frozen residual_price label_bill)
open R67.Net (tag)
open R65.Supply.Transport (Trace Frame)
open scoped Classical
variable {V E D : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [DecidableEq D] [Fintype D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P F A W : Finset E} {H R : Finset D}
    {T : Finset (Era V E)} {h : History E} {Y : ℚ}
    {U J : Finset V} {x v z : V} {e : E} {d : D} {r : Era V E}
    {i j : Mask D} {I B S : Finset (Mask D)} {Y₀ : Finset (V × V)}
    {s : Mask D → ℚ} {τ : ℚ} {b : ListOf D} {full : Bool}


variable {a : Batch g P F h Y T s b full H}
namespace Batch
variable (a : Batch g P F h Y T s b full H)


def locked (p : a.State) (I : Finset (Mask D)) := Pouch.collected (a.names p) I

theorem original_union (p : a.State) (hs : I ⊆ a.entries) :
    a.locked p I ⊆ Pouch.collected b.packet a.entries := by
  intro d hd
  obtain ⟨i,hi,k,rfl⟩ := Pouch.enters.mp hd
  rcases a.offered p (hs hi) k with h|h
  · obtain ⟨j,_,he⟩ := mem_image.mp h
    exact Pouch.enters.mpr ⟨_,hs hi,j,he⟩
  exact h.2.2

def Consistent (p : a.State) (I : Finset (Mask D)) :=
  ∀ i ∈ a.entries,i ∉ I → a.alt i=true →
    (∃ d ∈ a.locked p I,i d≠0) → p.val i ∈ a.locked p I

theorem renew (p : a.State) (hs : I ⊆ a.entries) :
    ∃ p' : a.State, a.Consistent p' I ∧
      (∀ i ∈ I, a.packet p i=a.packet p' i) ∧
      (a.frame p).goods I=(a.frame p').goods I := by
  let new (i : Mask D) :=
    if h : i ∉ I ∧ ∃ d ∈ a.locked p I,i d≠0 then h.2.choose else p.val i
  have hv (i : Mask D) (hi : i ∈ a.entries) :
      i (new i)≠0 ∧ new i ∈ Pouch.collected b.packet a.entries := by
    unfold new
    split
    next h => exact ⟨h.2.choose_spec.2,a.original_union p hs h.2.choose_spec.1⟩
    exact p.property i hi
  let p' : a.State := ⟨new,hv⟩
  have he (i) (hi : i ∈ I) : p'.val i=p.val i := dite_eq_right fun h => h.1 hi
  have ha (i) (hi : i ∈ I) : a.names p i=a.names p' i := by
    unfold names modeOf
    rw [he _ hi]
  have hb (i) (hi : i ∈ I) : a.packet p i=a.packet p' i := congrArg (liftPacket V) (ha _ hi)
  have hx : a.locked p I=a.locked p' I := Net.same_packet ha
  refine ⟨p',?_,hb,?_⟩
  · intro i _ hi _ h
    rw [←hx] at h ⊢
    change new i ∈ _
    unfold new
    rw [dite_eq_left ⟨hi,h⟩]
    exact (show i ∉ I ∧ ∃ d ∈ a.locked p I,i d≠0 from ⟨hi,h⟩).2.choose_spec.1
  change ((jobs D a.base ∪ Pouch.collected (a.packet p) (I ∩ a.entries)).biUnion a.route) =
    (jobs D a.base ∪ Pouch.collected (a.packet p') (I ∩ a.entries)).biUnion a.route
  rw [inter_eq_left.mpr hs,Net.same_packet hb]

def family (τ : ℚ) :
    Net.Source.Family (graph g P H) (jobs D a.base) a.entries (g.publicTime P h) (a.value τ)
      rangePrice (packSize*(graph g P H).bill (material P a.carrier H)) a.State where
  packet := a.packet
  sheet p := (a.frame p).sheet
  first := a.start
  consistent := a.Consistent
  refresh p _ hi := a.renew p hi
  receipt p := (a.frame p).bill (a.value τ)
  earns p := (a.frame p).earns (a.value τ)

def receipt (τ : ℚ) (c : ℚ) : Prop :=
  ∃ p : a.State,∃ I ⊆ a.entries,a.Consistent p I ∧ (a.frame p).bill (a.value τ) I=c

theorem priced_for (τ : ℚ) (relay : Bool) :
    Sale.Underwrites (graph g P H) (shelf g P h s τ b full)
      (g.publicTime P h) (optional g P h s τ) (settings relay)
      (jobs D a.base) a.entries (a.receipt τ) := by
  refine ⟨a.State,_,a.value τ,a.family τ,?_,?_⟩
  · exact a.select τ
  exact fun p I hi hp => ⟨p,I,hi,hp,rfl⟩

theorem inl_word (p : a.State) (hs : I ⊆ a.entries) :
    (Sum.inl d : Task V D) ∈ (a.frame p).wordsAt I ↔ d ∈ a.locked p I := by
  change (Sum.inl d : Task V D) ∈ jobs D a.base ∪
    Pouch.collected (a.packet p) (I ∩ a.entries) ↔ _
  rw [inter_eq_left.mpr hs]
  simp only [jobs,locked,mem_union,Pouch.enters,packet,liftPacket]
  simp

theorem basis_held (p : a.State) (I : Finset (Mask D)) :
    jobs D a.base ⊆ (a.frame p).wordsAt I :=
  subset_union_left

theorem either_task (p : a.State) (hs : I ⊆ a.entries) {q : Task V D}
    (hq : q ∈ (a.frame p).wordsAt I) :
    q ∈ jobs D a.base ∨ ∃ j ∈ I,∃ k,q=Sum.inl (a.names p j k) := by
  rcases mem_union.mp hq with h|h
  · exact .inl h
  change q ∈ Pouch.collected (a.packet p) (I ∩ a.entries) at h
  rw [inter_eq_left.mpr hs] at h
  obtain ⟨i,hi,k,rfl⟩ := Pouch.enters.mp h
  exact .inr ⟨_,hi,k,rfl⟩

end Batch
end
end R65.Supply.Pins
