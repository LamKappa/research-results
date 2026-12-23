import Reduction
namespace UnknownLocations.Reverse
open Lift Observed
variable {r A B : List Job} {β η : Rat} {k : Nat} {Z : List Job → Log}

def canon (tab : Static.Table) :=
  (List.range tab.tail.length).map fun i =>
    Job.mk (i+1) 0 ((tab.tail[i]?.getD []).take (i+1))

def number (r : List Job) := code depot r dist (fun _ => 0)
def solveStatic (k : Nat) (Z : List Job → Log) (tab : Static.Table) :=
  (reduced k Z (canon tab)).map Job.id

theorem sep_nd (h : Separated r) : (depot::r).Nodup := by
  exact List.nodup_iff_pairwise_ne.mpr (h.imp (fun a b => by subst_vars;exact a (self_dist _)))

theorem site_metric (h : SiteMetric r) : Metric depot r dist :=
  ⟨fun x _ => self_dist x,fun x _ y _ => symm x y,h.2⟩

theorem canonical (h : SiteMetric r) : canon (matrix r) = r.map (number r) := by
  have n := sep_nd h.1
  have tail : (matrix r).tail = r.map (fun x => (depot::r).map (dist x)) := rfl
  rw [canon,tail]
  apply List.ext_getElem (by simp)
  intro i hi hj
  have hn : i < r.length := by simpa using hj
  have hr : i < (r.map (fun x => (depot::r).map (dist x))).length := by simpa
  have ne : r[i] ≠ depot := fun e => (List.nodup_cons.mp n).1 (e ▸ List.getElem_mem hn)
  have e : (depot::r).idxOf r[i] = i+1 :=
    n.idxOf_getElem (i+1) (by simp [hn])
  rw [List.getElem_map,List.getElem_range,List.getElem?_eq_getElem hr,List.getElem_map,
      List.getElem_map]
  simp only [Option.getD_some,number,code,ne,↓reduceIte,e,List.map_take]

theorem canon_cal (h : SiteMetric r) : Calendar (canon (matrix r)) := by
  rw [canonical h]
  apply valid (site_metric h) (sep_nd h.1) (fun _ _ => Rat.le_refl)
  exact (List.nodup_cons.mp (sep_nd h.1)).2.imp (fun _ => Rat.le_refl)

theorem canon_sep (h : SiteMetric r) : Separated (canon (matrix r)) := by
  rw [canonical h]
  have e : depot :: r.map (number r) = (depot::r).map (number r) := by
    rw [List.map_cons];rw [show number r depot = depot from zer ..]
  unfold Separated;rw [e]
  exact List.pairwise_map.mpr (h.1.imp_of_mem (fun a b u => by
    rw [number,exact_dist (site_metric h) a b];exact u))

theorem walk_number (h : SiteMetric r) (a : Job) (ha : a ∈ depot::r) (sb : B ⊆ r) :
    walk (number r a) (B.map (number r)) = walk a B := by
  induction B generalizing a with
  | nil =>
    have eq : dist (number r a) (number r depot) = dist a depot :=
      exact_dist (site_metric h) ha (.head _)
    rwa [show number r depot = depot from zer ..] at eq
  | cons x xs ih =>
    obtain ⟨hx,sl⟩ := List.cons_subset.mp sb
    have eq : dist (number r a) (number r x) = dist a x :=
      exact_dist (site_metric h) ha (.tail _ hx)
    rw [List.map_cons,walk,walk,eq,ih _ (.tail _ hx) sl]

theorem unnumber (h : SiteMetric r) (sb : B ⊆ r) :
    walk depot (B.map (number r)) = walk depot B := by
  have e := walk_number h depot (.head _) sb
  rwa [show number r depot = depot from zer ..] at e

theorem translated (Zok : Necessary Z β) (hb : 1 ≤ β) (hk : 0 < k)
    (slack : β+4 ≤ (k:Rat)*η) : Plain (β-1+η) (solveStatic k Z) := by
  intro r h
  obtain ⟨p,w⟩ := reduction (canon_cal h) (canon_sep h) Zok hb hk slack
  have p' : (reduced k Z (canon (matrix r))).Perm (r.map (number r)) := p.trans (by rw [canonical h])
  obtain ⟨l,pl,eq⟩ := Static.pull (number r) p'
  have e : readTour (solveStatic k Z) r = l := by
    rw [readTour,solveStatic,←eq,List.map_map,List.map_map]
    exact (List.map_congr_left (g:=id) (fun x hx =>
      retrieve (r:=fun _ => 0) (d:=dist) (List.mem_cons.mpr (.inr (pl.subset hx))))).trans
        (List.map_id _)
  rw [e]
  refine ⟨pl,?_⟩
  intro path ord
  have pm : (path.map (number r)).Perm (canon (matrix r)) := by rw [canonical h];exact ord.map _
  have goal := w _ pm
  rwa [←eq,unnumber h pl.subset,unnumber h ord.subset] at goal
end UnknownLocations.Reverse
