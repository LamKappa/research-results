import RP.SF165.Supply.TimeTrial
import RP.SF165.Supply.TimeGraph

/-! Full search in both time models. All graph, roster, price and
threshold inputs are public. Uniformity across graph sizes is retained. -/
namespace R65.Supply.Cost
noncomputable section
open Tempo (Scale Word)
open Tempo.Joint
open QCode Finset
open R67 hiding Net Menu Width Pouch center packSize prec Setup
open R65.Supply.Sale
open scoped Classical

variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i,V i} {e : ∀ i,E i} {d : ∀ i,D i}
    {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Menu (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}

open R65.Supply.Pins
variable {h : ∀ i,History (E i)} {s : ∀ i,Mask (D i) → ℚ}
    {K L₀ Z₀ : ∀ i, Finset (Mask (D i))} {u : ∀ i,Mask (D i)}
    {R H : ∀ i, Finset (D i)} {Z : ∀ i, Finset (V i × V i)}
    {b₀ : ∀ i, ListOf (D i)}
    {goods : ∀ i,Finset (Material (E i) (D i))}
    {ticket : ∀ i, Option (Task (V i) (D i))}
    {v : ∀ i,Mask (D i) → Option (D i)}
    {p : ∀ i,Option (D i)}

theorem viewed (hh : Public m x g P h) (hb : ListWord m x b₀) (k : Kind) :
    ListWord m x (fun i => k.view (g i) (P i) (h i) (b₀ i)) := by
  cases k
  · exact hb
  · exact primary hh hb
  exact primary hh hb

theorem attempt (hh : Public m x g P h) (hs : CanCall m x s) (ht : Ready m x t)
    (hb : ListWord m x b₀) (k : Kind)
    (hl : ∀ i,Law (g i) (P i) (h i) (k.view (g i) (P i) (h i) (b₀ i)))
    (hr : Ready m x R) (ha : Ready m x H) (hz : Ready m x Z) (hk : Ready m x K)
    (hc : ∀ i,(K i).card≤rootCap k.base) :
    Ready m x (fun i => Pins.attempt (g i) (P i) (h i) (s i) (t i) (b₀ i) k
      (R i) (H i) (Z i) (K i)) := by
  have hv := viewed hh hb k
  have hq : Controller m x (fun i => Pins.graph (g i) (P i) (H i))
      (fun i => Pins.shelf (g i) (P i) (h i) (s i) (t i)
        (k.view (g i) (P i) (h i) (b₀ i)) k.all)
      (fun i => (g i).publicTime (P i) (h i))
      (fun i => optional (g i) (P i) (h i) (s i) (t i)) k.setup.C :=
    ⟨graph hh.graph hh.prior ha,shelf hh hs ht hv k.all,hh.time,cappedPrize hh hs ht⟩
  have hw := register hh ha hk _ hc
  exact hq.run (k.setup.b*k.setup.cap) (k.setup.b*k.setup.jobs)
    (pool hh hr ha hv) (jobs D hz) (hw.setSum _ (fun r _ hi _ => publicPrize hh hs ht r _ hi))
    (fun i a he => R67.Net.exposure_iff.mpr ((hl i).listed (quiet he).1))

theorem byKind (hh : Public m x g P h) (hs : CanCall m x s) (ht : Ready m x t)
    (hb : ListWord m x b₀) (k : Kind)
    (hl : ∀ i,Law (g i) (P i) (h i) (k.view (g i) (P i) (h i) (b₀ i))) :
    Ready m x (fun i => Pins.byKind (g i) (P i) (h i) (s i) (t i) (b₀ i) k) := by
  apply (requests hh k.base (rootCap k.base)).serial.search
  intro J j y r a he hn
  have hc (i) := (in_requests.mp (mem_serial.mp (hn i))).2.2.2.2.1
  have ha := he.proj1.proj2
  have ht' := attempt (hh.via r) (hs.via r) (ht.via r) (hb.via r) k (fun _ => hl _)
    he.proj1.proj1 ha he.proj2.proj1 he.proj2.proj2 hc
  have hw := register (hh.via r) ha he.proj2.proj2 _ hc
  apply ht'.mapOpt
  intro L l w q z hz _
  have u := r.comp q
  exact submit (hh.via u) (hs.via u) (ht.via u) ((viewed hh hb k).via u) k.all
    (ha.via q) hz.proj1 (hz.proj2.proj2.flag.ite (hw.via q) (Ready.vac ..)) hz.proj2.proj1

theorem testSheets (hh : Public m x g P h) (hd : Ready m x d)
    (hs : CanCall m x s) (ht : Ready m x t)
    (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i)) :
    Ready m x (fun i => searchSheets (g i) (P i) (h i) (d i) (s i) (t i)) := by
  apply Ready.fixedSearch
  intro a ha
  have hv := menus hh (Grades.indexAt a)
  apply hv.enum.indexSearch
  intro J j y r z hz
  have hb := actual (hh.via r) (hv.point r z hz) (hd.via r) a
  apply Ready.fixedSearch
  intro k _
  exact byKind (hh.via r) (hs.via r) (ht.via r) hb k
    (fun i => k.law (hp _) (actual_list (hp _) (List.mem_range.mp ha) _ (List.get_mem _ (z i))).1)

theorem test (hh : Public m x g P h) (hd : Ready m x d)
    (hs : CanCall m x s) (ht : Ready m x t)
    (hp : ∀ i,(g i).Progress (P i) (g i).cost (h i)) :
    Ready m x (fun i => R65.Supply.search (g i) (P i) (h i) (d i) (s i) (t i)) := by
  have hr := rankSale hh (publicPrize hh hs ht) (Ready.fixed _ _ Cfg.phys) Grades.seats
  apply hr.byOption
  · intro J j y r he
    exact ((testSheets hh hd hs ht hp).via r).change fun i => by
      unfold R65.Supply.search
      rw [he]
  exact fun _ _ hv he => hv.some.change fun i => by unfold R65.Supply.search;rw [he]

end
end R65.Supply.Cost
