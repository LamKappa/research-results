import RP.SF165.Supply.Ambient
import RP.SF165.Supply.Settlement

/-! One owner batch. The mode (ordinary or alternative) is chosen in
the comparison. Only the alternative's actual name may be refreshed.
All selected names are from the original union of advertised lists. -/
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

def available (b : ListOf D) (S : Finset (Mask D)) (alt : Mask D → Bool) (i : Mask D) (d : D) :=
  d ∈ (b.packet i).items ∨
    (alt i=true ∧ i d ≠ 0 ∧ d ∈ Pouch.collected b.packet S)

structure Batch (g : Net V E D) (P F : Finset E) (h : History E) (Y : ℚ)
    (T : Finset (Era V E)) (s : Mask D → ℚ) (b : ListOf D) (full : Bool)
    (H : Finset D) where
  clock : ActualClock g P F h Y T
  history : g.Progress P g.cost h
  market : Stated g P h s
  law : Law g P h b
  near : b.near g P h Grades.reach
  carrier : Finset E
  base : Finset (V × V)
  entries : Finset (Mask D)
  eligible : entries ⊆ b.enabled
  quietRows : ∀ i ∈ entries,silentOn H i
  duration : ∀ i ∈ entries,g.lastVisit P h i ≤ Grades.inv*g.publicTime P h i
  alt : Mask D → Bool
  flexibleAt : ∀ i ∈ entries,alt i=true → full=true ∧ flexible g P h s i
  route : Task V D → Finset (Material E D)
  root : ∀ t ∈ jobs D base,Trace (graph g P H) (material P carrier H) t (route t)
  active : ∀ i ∈ entries,∀ d,available b entries alt i d →
    Trace (graph g P H) (material P carrier H) (.inl d) (route (.inl d))
  slope : Finset V → ℚ
  floor : ∀ U,0 ≤ slope U
  budget : ∀ i ∈ entries,sumOver g T (fun _ U => if word g U=i then slope U else 0) ≤
    g.publicTime P h i


variable {a : Batch g P F h Y T s b full H}
namespace Batch
variable (a : Batch g P F h Y T s b full H)


def State := {μ : Mask D → D //
  ∀ i ∈ a.entries,i (μ i)≠0 ∧ μ i ∈ Pouch.collected b.packet a.entries}

def start : a.State :=
  ⟨fun i => b.packet i center,fun i hi =>
    ⟨a.law.marks _ (a.eligible hi) center,Pouch.enters.mpr ⟨i,hi,center,rfl⟩⟩⟩

def modeOf (p : a.State) (i : Mask D) :=
  if i ∈ a.entries ∧ a.alt i=true then some (p.val i) else none

def names (p : a.State) (i : Mask D) : Pouch D :=
  match a.modeOf p i with
  | none => b.packet i
  | some d => fun _ => d

def packet (p : a.State) (i : Mask D) := liftPacket V (a.names p i)

def value (τ : ℚ) (i : Mask D) :=
  if i ∈ a.entries ∧ a.alt i=true then alternate g P h s τ i else optional g P h s τ i

theorem expanded (p : a.State) (hi : i ∈ a.entries) (hv : a.alt i=true) :
    a.names p i = fun _ => p.val i := by rw [names,modeOf,ite_eq_left ⟨hi,hv⟩]

theorem retained (p : a.State) (hv : a.alt i=false) : a.names p i=b.packet i := by
  rw [names,modeOf,ite_eq_right (fun h => Bool.eq_false_iff.mp hv h.2)]

theorem offered (p : a.State) (hi : i ∈ a.entries) (k : Width) :
    available b a.entries a.alt i (a.names p i k) := by
  cases h₁ : a.alt i with
  | false => rw [a.retained p h₁];exact .inl (Pouch.has ..)
  | true => rw [a.expanded p hi h₁]; exact .inr ⟨h₁,p.property i hi⟩

theorem publicRow (hi : i ∈ a.entries) : i ∈ g.labels P h :=
  a.law.listed (a.eligible hi)

theorem supported (hi : i ∈ a.entries) (hd : available b a.entries a.alt i d) : i d≠0 := by
  rcases hd with h|h
  · obtain ⟨k,_,rfl⟩ := mem_image.mp h
    exact a.law.marks i (a.eligible hi) k
  exact h.2.1

theorem visible (hi : i ∈ a.entries) (hd : available b a.entries a.alt i d) :
    d ∈ ports g P h b i := by
  rcases hd with h|h
  · exact mem_union_left _ h
  exact extra_port (a.flexibleAt i hi h.1).2.1 h.2.1

theorem first_near (hi : i ∈ a.entries) (hd : available b a.entries a.alt i d)
    {e : D} (he : available b a.entries a.alt i e) (k k' : Bool) :
    (graph g P H).within (explicitEnd g d k) (explicitEnd g e k') (Grades.reach*g.publicTime P h i) :=
  Pins.within H (a.near i (a.eligible hi) _ (a.visible hi hd) _ (a.visible hi he) k k')

theorem legal (τ : ℚ) (p : a.State) (i : Mask D) :
    a.modeOf p i ∈ (table g P h s τ b full i).choices := by
  unfold modeOf
  split
  next he =>
    obtain ⟨h₁,h₂⟩ := a.flexibleAt _ he.1 he.2
    exact table_mode.mpr ⟨h₁,h₂,(p.property i he.1).1⟩
  exact Sale.Menu.normal _

theorem select (τ : ℚ) (p : a.State) :
    Sale.Selection (shelf g P h s τ b full) (optional g P h s τ)
      (a.packet p) (a.value τ) := by
  intro i
  obtain ⟨hm,he,hh⟩ := original (V:=V) (a.legal τ p i)
  refine ⟨_,hm,?_,?_⟩
  · unfold shelf
    rw [he]
    unfold packet names
    cases a.modeOf p i <;> rfl
  unfold shelf
  rw [hh]
  unfold modeOf value
  split
  next he => exact (alt_pay a.history a.market (a.publicRow he.1) (a.flexibleAt _ he.1 he.2).2).symm
  exact (sub_zero _).symm

theorem fund : ∑ i ∈ a.entries,g.publicTime P h i ≤ (graph g P H).bill (material P a.carrier H) := by
  apply funded a.clock a.history (a.eligible.trans a.law.listed) a.quietRows
  intro i hi
  let d := b.packet i center
  have hroute := a.active _ hi d (.inl (Pouch.has ..))
  exact ⟨d,a.law.marks _ (a.eligible hi) _,(graph g P H).lift_walk hroute.walk hroute.sub⟩

def frame (p : a.State) :
    Frame g T (graph g P H) (material P a.carrier H) (g.publicTime P h) where
  roots := jobs D a.base
  entries := a.entries
  packet := a.packet p
  route := a.route
  primary := a.root
  optional _ hi k := a.active _ hi _ (a.offered p hi k)
  localFee _ hi j k := a.first_near hi (a.offered p hi j.1) (a.offered p hi k.1) j.2 k.2
  nn := g.public_nn P h
  positive _ hi := R67.Net.exposure_iff.mpr (a.publicRow hi)
  fund := a.fund
  horizon := fun _ ht => R67.Era.time_prefix a.clock ht
  duration _ hr _ hu hi := (R67.Era.late_bound a.clock a.history hr hu).trans (a.duration _ hi)
  enabled U := silentOn H (word g U)
  slope := a.slope
  nonnegative := a.floor
  budget := a.budget
  physical _ he := physical a.clock a.history he

end Batch
end
end R65.Supply.Pins
