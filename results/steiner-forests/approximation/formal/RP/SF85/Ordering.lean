import RP.SF85.Sales
import RP.SF85.SellerTable
namespace R85
open Finset
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype D]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {i j : Mask D} {d : D} {t : ℕ}


abbrev Workshop (E D : Type) := Rates.Server (Mask D) (Bid E D)

def periods : ℕ := 10^12

namespace Net
def counter (g : Net V E D) (P : Finset E) (h : History E)
    (hp : (g.labels P h).Nonempty) : Rates.Desk (Mask D) where
  keys := g.labels P h
  y := g.publicTime P h
  positive _ := exposure_iff.mpr
  active := hp
  far := fun _ => false

variable [QCode D]

def purchases (g : Net V E D) (P : Finset E) (h : History E)
    (hp : (g.labels P h).Nonempty) (q : Workshop E D) :=
  let b := g.counter P h hp
  b.fast q b.keys.serial

def release (g : Net V E D) (P : Finset E) (h : History E)
    (hp : (g.labels P h).Nonempty) (q : Workshop E D) (S : Finset E) : Market E D :=
  Sale.exportBook S (g.purchases P h hp q) (g.counter P h hp).rounds

def burden (Y T L : ℚ) := 2*u*(T-Y)-k*L+10000*ε*T

variable [DecidableEq D]

def TrueOrder (g : Net V E D) (P : Finset E) (h : History E) (x : Sale E D) :=
  g.Proper P h x ∧ Bid.Auth g P (Badge.wanted g P h periods) x.actual

def Account (g : Net V E D) (P : Finset E) (h : History E)
    (w : Mask D → ℚ) (s v : Mask D → ℚ) :=
  ∑ i ∈ g.labels P h,(s i*g.publicTime P h i-J*w i)*v i

variable [Fintype E]

structure Compares (g : Net V E D) (P : Finset E) (h : History E)
    (hp : (g.labels P h).Nonempty) (q : Workshop E D) : Prop where
  sells : let d := g.counter P h hp
          ∀ t, Rates.pricesOK d t → ∀ z, q.test t = some z → d.Used t z ∧ g.TrueOrder P h z
  rejects : let d := g.counter P h hp
            ∀ F, g.Minimal P F → ∀ A p K L,
              g.Groups P h A p (realIds V (P ∪ F)) K L →
              ∃ s lead, g.Routing P F s ∧
              ∀ t, Rates.pricesOK d t → q.test t = none →
                d.Weights (q.level t) ∧
                g.Account P h (g.travel P F h periods s lead) t (q.level t) ≤
                  burden (g.volume h P) (g.bill F) L

variable {q : Workshop E D} {hp : (g.labels P h).Nonempty}
    (hh : g.Progress P g.cost h) (hc : g.Compares P h hp q)

include hh hc
theorem sold_book (a : g.HighRun P h) (hf : g.Minimal P F) :
    let M := g.release P h hp q a.actual
    M.Local g P (g.publicTime P h) (g.volume h P) ∧ Nonempty (M.Ready g P h F) ∧
    M.count ≤ (g.counter P h hp).rounds*(g.labels P h).card := by
  intro M
  let Y := g.volume h P
  let T := g.bill F
  let d := g.counter P h hp
  obtain ⟨K,L,he,hy,_,hs⟩ := a.analysis hh hf.serves
  obtain ⟨s,lead,hr,ha⟩ := hc.rejects _ hf _ _ _ _ he
  let w := g.travel P F h periods s lead
  have hb := (current (n:=periods) hh hp hf hr lead).1
  have ht : d.Works q w (burden Y T L) (g.TrueOrder P h) :=
    ⟨fun _ => rfl,fun _ _ => hb _,hc.sells,ha⟩
  obtain ⟨hv,hlength,hn,hd,hl⟩ := Rates.Desk.accumulated ht
  have heq : d.Y = Y := labels_sum hh
  rw [heq] at hd hl
  have hev : d.result q = g.purchases P h hp q :=
    (Rates.Desk.same (m:=d) (L:=d.keys.serial) (fun _ hi => mem_serial.mpr hi) q).symm
  rw [hev] at hv hlength hn hd hl
  have proper := fun x h => (hv x h).1
  refine ⟨Sale.valid proper hh (a.feasible hh) d.rounds_pos hn hd,?_,hlength⟩
  have posted : M.Posted g P h periods := fun i =>
    (hv _ ((g.purchases P h hp q).get_mem i)).2
  apply posted.usable hh hp hf hr lead
  refine ⟨L,hy,hs,?_⟩
  have hyt : Y ≤ T := (g.vol_cover hh g.nn (g.covers_true hf.serves)).trans_eq (g.value_true F)
  have ht0 : 0 ≤ T := g.bill_nn F
  change k*L+p*(Sale.exportBook a.actual (g.purchases P h hp q) d.rounds).C g -
    J*(Sale.exportBook a.actual (g.purchases P h hp q) d.rounds).earned w ≤ 2*u*(T-Y)+compErr*T
  rw [Sale.value proper,Sale.gain proper]
  change p*_ - J*_ ≤ burden Y T L+5*ε*Y at hl
  unfold burden at hl
  unfold compErr
  unfold ε at hl ⊢
  linarith only [hl,hyt,ht0]

end Net
end
end R85
