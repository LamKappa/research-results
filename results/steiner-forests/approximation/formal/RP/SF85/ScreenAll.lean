import RP.SF85.Rooms
namespace R85.Parcel
open Finset Port
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [DecidableEq E] {g : Net V E D} {P F : Finset E} {h : History E}
  {A : Finset D} {H S T B L : Finset (Mask D)} {i j : Mask D} {d : D}
  {f : Mask D → Pouch D} {n t : ℕ} {u v : Prices D} {r : ℚ}

variable [QCode V] [QCode D] [Fintype E] {m : Setup}
   {b : ListOf D} {x : Bid E D} {s : Prices D}

def entries (g : Net V E D) (P : Finset E) (h : History E) (m : Setup) :=
  registered (g.labels P h) (m.b*m.n) (rights g P h)
def once (g : Net V E D) (P : Finset E) (h : History E) (m : Setup)
    (b : ListOf D) (u : Prices D) (a : Finset D × Finset (Mask D)) :=
  let q := ready b a.1 a.2
  (evaluateAll (prepaid g P) b.packet (g.publicTime P h) m.C
      (m.b*m.cap) (m.b*m.jobs) u q).map (columnOf P b.packet q)
def tryList (g : Net V E D) (P : Finset E) (h : History E) (m : Setup)
    (b : ListOf D) (u : Prices D) :=
  (entries g P h m).serial.findSome? (once g P h m b u)
def Sells (g : Net V E D) (P : Finset E) (h : History E) (u : Prices D) (x : Bid E D) :=
  x.claim ⊆ g.labels P h ∧ Bid.Auth g P (rights g P h) x ∧
    p*g.bill x.buy < ∑ i ∈ x.claim,u i
def Denied (g : Net V E D) (P : Finset E) (h : History E) (m : Setup)
    (b : ListOf D) (u : Prices D) :=
  ∀ A : Finset D,∀ B ⊆ g.labels P h,A.card ≤ m.b*m.n →
    Resolves A (B.biUnion (rights g P h)) →
    Certified (prepaid g P) b.packet u
      (checked (prepaid g P) b.packet (g.publicTime P h) m.C)
      (ready b A B) (m.b*m.cap) (m.b*m.jobs)

omit [Fintype E] [QCode V] [QCode D] in
theorem as_entry (hb : Law g P h b) (he : (A,B) ∈ entries g P h m) :
    Valid g P h b (ready b A B) :=
  ⟨hb,(registration he).1,(registration he).2.1,rfl⟩

theorem first_sell (hh : g.Progress P g.cost h) (hb : Law g P h b)
    (he : tryList g P h m b u=some x) : Sells g P h u x := by
  obtain ⟨⟨A,B⟩,h1,h2⟩ := List.exists_of_findSome?_eq_some he
  obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h2
  have ha := as_entry hb (mem_serial.mp h1)
  exact ha.actual (all_given (ha.separate hh)
    (fun _ hi => Net.exposure_iff.mpr (ha.listed hi)) hz)

theorem no_sell (hb : Law g P h b) (hn : b.near g P h m.C.lamp.M)
    (hu : ∀ i ∈ g.labels P h,u i ≤ g.publicTime P h i)
    (ht : ∀ i ∈ g.labels P h,0 ≤ u i)
    (he : tryList g P h m b u=none) : Denied g P h m b u := by
  intro A B hv hc hr
  have hz := Badge.extension g P h periods
  obtain ⟨L,hl,hs⟩ := register hv (fun i hi => ⟨hz.main i,hz.kept i hi⟩) hr hc
  have h₁ := List.findSome?_eq_none_iff.mp he (A,L) (mem_serial.mpr hl)
  have ha := as_entry (m:=m) hb hl
  have h₀ := clear
    (fun _ hi => Net.exposure_iff.mpr (ha.listed hi)) (fun _ hi => hu _ (ha.listed hi))
    (fun i hi => hn i (ha.fresh hi).1) (Option.map_eq_none_iff.mp h₁)
  intro K hk hc
  obtain ⟨pr,hp,hk',hf⟩ := h₀ K hk hc
  refine ⟨pr,hp,hk',?_⟩
  intro c hh
  have hcost : ∑ i ∈ B,u i ≤ ∑ i ∈ L,u i :=
    sum_le_sum_of_subset_of_nonneg hs (fun i hi _ => ht i (ha.base hi))
  exact (add_le_add hcost le_rfl).trans (hf c hh)
end
end R85.Parcel
