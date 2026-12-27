import Candidate.Offline2087.ChargeInterval
namespace Offline2087.Rent
open OnlineRTSP OnlineRTSP.Network Quota

namespace Ground
variable {V : Type} [DecidableEq V] {a : Ground V} {p : Marking V} {t u : Rat}
    {k x y : V} {e : Edge V} {s : Payment V} {l : List (Payment V)} {c : Circle.Cell}


theorem width (a : Ground V) (p : Marking V) (t u : Rat) :
    2*total (a.span p t u)=(u-t)*(p.free.length:Rat) := by
  have k (c : Circle.Cell) : total (a.round p c)=(p.free.length:Rat)*(Circle.len c/2) := by
    rw [total,round,sum_map]
    exact sumOn_constant _ _
  rw [total,span,sum_flat]
  change 2*sumOn _ (fun b => total (a.round p b))=_
  simp only [k]
  rw [←sum_left,←Circle.total t u (a.xs.map a.height),←sum_scale]
  apply sumOn_congr;intro v _;grind

theorem load_span {t u : Rat} (h : a.Sound) (pos : 0≤t) (p₀ : t<u)
    (cap : a.separated p u) (nd : p.free.Nodup) (m : Within a.xs e) :
    2*load (a.span p t u) e ≤ a.room e t-a.room e u := by
  rw [load,span,sum_flat,←sum_left]
  rw [←telescope (a.room e) t u (a.xs.map a.height)]
  exact sumOn_mono _ (fun c v => (tick pos p₀ v cap).payment h nd m)

def support (a : Ground V) :=
  ((0:Rat)::(Network.complete a.xs).map (fare a.d)) ++
    (Network.complete a.xs).map (fun e => 2*fare a.d e)
def area (a : Ground V) (l : List V) (t : Rat) (x : V) :=
  decide (x ∈ a.xs ∧ a.height x≤t ∧ a.near x∈l)
def named (a : Ground V) (s : V → Bool) :=
  ∃ l : List V, l ⊆ a.W ∧ l.Nodup ∧ ∃ t ∈ a.support, s=a.area l t
structure Legal (a : Ground V) (s : Payment V) : Prop where
  positive : 0<s.weight
  included : ∀ x, s.side x=true → x∈a.xs
  touches : ∃ x ∈ a.W, s.side x=true
  excludes : s.side a.root=false
  generated : a.named s.side

theorem names (a : Ground V) (h : a.Sound) (p : Marking V) (k : V) {t : Rat} (m : t∈a.support) :
    a.named (a.sector p k t) := by
  let Z := fun x => decide (p.label x=k)
  refine ⟨a.W.filter Z,(List.filter_sublist).subset,h.clean.filter Z,t,m,?_⟩
  funext x
  simp only [sector,area,List.mem_filter,Z,h.nearest x,decide_eq_true_eq,true_and]

theorem Interval.near_label (v : a.Interval p c) (h : a.Sound) {x : V} (m : x∈a.W) :
    p.label (a.near x)=p.label x := by
  have z := v.positive;have k := v.rise
  have b : a.d.d x (a.near x)=0 := (at_terminal m).1
  by_cases d : p.label (a.near x)=p.label x
  · exact d
  have u : c.2≤a.d.d x (a.near x) := v.sep (x,a.near x) ⟨m,h.nearest x⟩ (Ne.symm d)
  grind

theorem Interval.member (v : a.Interval p c) (h : a.Sound) (r : Recognized a.W [a.root] a.root p)
    (m : c.1 ∈ a.support) (u : k ∈ p.free) :
    a.Legal (a.event p c k) := by
  refine ⟨show 0<(c.2-c.1)/2 by have := v.rise;grind,?_,?_,?_,a.names h p k m⟩
  · intro x g
    simp only [event,sector,decide_eq_true_eq] at g
    exact g.1
  · obtain ⟨x,t,b⟩ := r.used k u
    exact ⟨x,t,decide_eq_true ⟨h.included t,by rw [(at_terminal t).2];exact v.positive,
      (v.near_label h t).trans b⟩⟩
  · have z : p.label (a.near a.root)=a.root :=
      (v.near_label h h.root).trans (r.rootLabel _ (.head _))
    have k : k≠a.root := fun e => r.excluded (e ▸ u)
    simp only [event,sector,z];grind

theorem span_mem :
    s ∈ a.span p t u ↔ ∃ c ∈ a.cutTimes t u, ∃ k ∈ p.free, a.event p c k=s := by
  simp only [span,round,List.mem_flatMap,List.mem_map]

theorem span_legal (h : a.Sound) (r : Recognized a.W [a.root] a.root p)
    (m : t∈a.support) (z : 0≤t) (lt : t<u) (d : a.separated p u)
    (n : s∈a.span p t u) : a.Legal s := by
  obtain ⟨c,g,k,f,rfl⟩ := span_mem.mp n
  refine (tick z lt g d).member h r ?_ f
  rcases (Circle.range lt g).2.2.2.1 with a₀|b
  · rw [a₀];exact m
  obtain ⟨v,i,x⟩ := List.mem_map.mp b
  rw [←x]
  exact List.mem_append_right _ (List.mem_map.mpr
    ⟨(v,a.near v),in_complete.mpr ⟨i,h.included (h.nearest v)⟩,rfl⟩)
end Ground
end Offline2087.Rent
