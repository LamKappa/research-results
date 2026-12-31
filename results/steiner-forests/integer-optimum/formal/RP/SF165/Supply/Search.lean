import RP.SF165.Supply.Trial
import RP.SF165.Supply.Filter
import RP.SF165.Supply.Spread

/-! The entire price step is a deterministic search in the current
input graph and the ordinary history. The private forest does not occur
in the arguments of the algorithm. -/
namespace R65.Supply
noncomputable section
open Finset
open R67 hiding Net Width Pouch center packSize prec Menu Setup
open scoped Classical

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
    [DecidableEq E] [DecidableEq V] [DecidableEq D]
    [QCode V] [QCode E] [QCode D]
    {g : Net V E D} {P : Finset E} {h : History E}
    {b : ListOf D} {d : D} {s : Mask D → ℚ} {τ : ℚ}
    {A R H : Finset D} {Y : Finset (V × V)} {G B : Finset (Mask D)}
    {kind : Kind} {t : Pricing.Order E D}

namespace Pins

def attempt (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ) (τ : ℚ)
    (b : ListOf D) (kind : Kind)
    (R H : Finset D) (Y : Finset (V × V)) (G : Finset (Mask D)) :=
  let cfg := kind.setup
  let z := kind.view g P h b
  let B := registered g P h H G
  Sale.run (graph g P H) (shelf g P h s τ z kind.all) (g.publicTime P h) (optional g P h s τ)
    cfg.C (cfg.b*cfg.cap) (cfg.b*cfg.jobs) (pool z R H) (jobs D Y) (∑ i ∈ B,awards g P h s τ i)

def once (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ) (τ : ℚ)
    (b : ListOf D) (kind : Kind) (r : Request V D) :=
  let z := kind.view g P h b
  let H := r.1.2
  let B := registered g P h H r.2.2
  (attempt g P h s τ b kind r.1.1 H r.2.1 r.2.2).map fun x =>
    submit g P h s τ z kind.all H x.1 (if x.2.2 then B else ∅) x.2.1

def byKind (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ) (τ : ℚ)
    (b : ListOf D) (kind : Kind) :=
  (requests g P h kind.base (rootCap kind.base)).serial.findSome?
    (once g P h s τ b kind)

def Denied (g : Net V E D) (P : Finset E) (h : History E) (s : Mask D → ℚ) (τ : ℚ)
    (b : ListOf D) (kind : Kind) :=
  let cfg := kind.setup
  let z := kind.view g P h b
  let n := rootCap kind.base
  ∀ R : Finset D,∀ H : Finset D,∀ Y : Finset (V × V), ∀ B ⊆ g.labels P h,
    R.card ≤ n → H.card ≤ 2*n → Y.card ≤ 2*n → WellFormed g kind.base R H Y →
    Reads g R Y B → (∀ i ∈ B,silentOn H i) →
    Sale.Certified (graph g P H) (shelf g P h s τ z kind.all)
      (g.publicTime P h) (optional g P h s τ)
      cfg.C (cfg.b*cfg.cap) (cfg.b*cfg.jobs) (pool z R H) (jobs D Y) (∑ i ∈ B,awards g P h s τ i)

theorem found (hh : g.Progress P g.cost h) (hs : Stated g P h s) (ht : 0 ≤ τ)
    (hb : Law g P h b)
    (he : byKind g P h s τ b kind = some t) :
    Successful g P h Cfg.phys (awards g P h s τ) t := by
  obtain ⟨⟨⟨R,H⟩,⟨Y,G⟩⟩,hm,h₀⟩ := List.exists_of_findSome?_eq_some he
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h₀
  have h₁ := (in_requests.mp (mem_serial.mp hm)).2.2.2.2.2.2
  have hvalid := kind.law hh hb
  have hu := Sale.winner (ready_lines hvalid) hx
  let B := registered g P h H G
  have hB : B ⊆ g.labels P h := fun _ hi => (reg_iff.mp hi).1
  have hC : ∀ i ∈ B,silentOn H i := fun _ hi => (reg_iff.mp hi).2.2
  have hv := hu.main
  have hcost := hu.strict
  change Successful _ _ _ _ _ (submit g P h s τ (kind.view g P h b) kind.all H x.1
    (if x.2.2 then B else ∅) x.2.1)
  cases hcase : x.2.2 with
  | false =>
    rw [hcase,ite_eq_right (by decide : ¬false=true)] at hv hcost
    have hh' : (graph g P H).onNames (jobs D ∅) x.1 := by simp [jobs,R67.Net.onNames]
    apply success hh hs ht hvalid hu.selected (empty g R ∅) (empty_subset _)
      (by simp) hh' hu.others
    simpa only [sum_empty] using hcost
  | true =>
    rw [hcase,ite_eq_left rfl] at hv hcost
    exact success hh hs ht hvalid hu.selected (registered_reads h₁) hB hC hv hu.others hcost

theorem missed (hb : Law g P h b) (hh : g.Progress P g.cost h) (ht : 0 ≤ τ)
    (hn : b.near g P h kind.setup.C.lamp.M)
    (he : byKind g P h s τ b kind = none) :
    Denied g P h s τ b kind := by
  unfold Denied
  dsimp only
  intro R H Y B hB hR hH hY hw hr hs
  obtain ⟨G,hG,hsub⟩ := register hR hH hY hw hr hB hs
  have hp := Option.map_eq_none_iff.mp (List.findSome?_eq_none_iff.mp he _ (mem_serial.mpr hG))
  have hu := Sale.denied (ready_lines (kind.law hh hb))
    (fun i _ => optional_cap g P h s ht i)
    (fresh_near (kind.near hn) (fun _ hi => (quiet hi).1)) hp
  intro K hk hcard m hm
  obtain ⟨pr,hp',hf,hw⟩ := hu K hk hcard m hm
  refine ⟨pr,hp',hf,?_⟩
  intro d hd
  have hsum : ∑ i ∈ B,awards g P h s τ i ≤ ∑ i ∈ registered g P h H G,awards g P h s τ i :=
    sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left ..)
  exact (add_le_add hsum le_rfl).trans (hw d hd)

end Pins

def searchSheets (g : Net V E D) (P : Finset E) (h : History E) (d : D)
    (s : Mask D → ℚ) (τ : ℚ) :=
  (List.range Grades.visits).findSome? fun j =>
    (sheets g P h (Grades.indexAt j)).findSome? fun z =>
      Kind.choices.findSome? (Pins.byKind g P h s τ (realList g P h j d z))

def search (g : Net V E D) (P : Finset E) (h : History E) (d : D)
    (s : Mask D → ℚ) (τ : ℚ) : Option (Pricing.Order E D) :=
  match rankSearch g P h Cfg.phys (awards g P h s τ) Grades.seats with
  | some t => some t
  | none => searchSheets g P h d s τ

def Rejected (g : Net V E D) (P : Finset E) (h : History E) (d : D)
    (s : Mask D → ℚ) (τ : ℚ) :=
  Rejects g P h Cfg.phys (awards g P h s τ) Grades.seats ∧
  ∀ j < Grades.visits,∀ z ∈ sheets g P h (Grades.indexAt j), ∀ k,
    Pins.Denied g P h s τ (realList g P h j d z) k

theorem success (hh : g.Progress P g.cost h) (hs : Stated g P h s) (ht : 0 ≤ τ)
    (he : search g P h d s τ=some t) :
    Successful g P h Cfg.phys (awards g P h s τ) t := by
  unfold search at he
  split at he
  next hr => cases he; exact rank_hit phys_pos.le hr
  obtain ⟨j,hj,h₁⟩ := List.exists_of_findSome?_eq_some he
  obtain ⟨z,hz,h₂⟩ := List.exists_of_findSome?_eq_some h₁
  obtain ⟨_,_,h₃⟩ := List.exists_of_findSome?_eq_some h₂
  exact Pins.found hh hs ht (actual_list hh (List.mem_range.mp hj) d hz).1 h₃

theorem rejection (hh : g.Progress P g.cost h) (_hs : Stated g P h s) (ht : 0 ≤ τ)
    (he : search g P h d s τ=none) :
    Rejected g P h d s τ := by
  unfold search at he
  split at he
  · contradiction
  next hr =>
    refine ⟨rank_miss hh phys_pos.le (fun _ => le_max_left ..) hr,?_⟩
    intro j hj z hz k
    have h₁ := List.findSome?_eq_none_iff.mp he _ (List.mem_range.mpr hj)
    have h₂ := List.findSome?_eq_none_iff.mp h₁ _ hz
    obtain ⟨hb,hn,_⟩ := actual_list hh hj d hz
    exact Pins.missed hb hh ht (hn.mono (k.setup.outer hj))
      (List.findSome?_eq_none_iff.mp h₂ _ (Kind.member k))

theorem Rejected.slot (hh : g.Progress P g.cost h) (he : Rejected g P h d s τ)
    (x : (spread hh d).Idx) (k : Kind) :
    Pins.Denied g P h s τ (contents hh d x) k :=
  he.2 _ x.1.isLt _ ((sheets g P h (Grades.indexAt x.1.val)).get_mem x.2) k

end
end R65.Supply
