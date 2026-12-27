import Candidate.Offline2087.HybridProgram

/-! §2.3. All responsibility variables and capacity variables are read
from one returned table. Each directed label names one undirected copy;
parallel or reversed copies both count towards the same cut. -/
namespace Offline2087.Color
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Polytope

abbrev Key (C V : Type) := C × V × Option V
def yKey {C V : Type} (i : C) (x : V) : Key C V := (i,x,none)
def xKey {C V : Type} (i : C) (e : Edge V) : Key C V := (i,e.1,some e.2)

structure System (C V : Type) where
  labels : List C
  seed : C
  vs : List V
  root : V
  ports : List V
  eligible : C → V → Bool
  cost : Edge V → Rat
  budget : C → Rat

structure Fraction (C V : Type) where
  Y : C → V → Rat
  X : C → Edge V → Rat

namespace System
variable {C V : Type} (s : System C V)
def edges := Network.complete s.vs
def keysAt (i : C) := (s.vs.map (yKey i))++(s.edges.map (xKey i))
def keys := s.labels.flatMap s.keysAt
def fromPoint (z : Vec (Key C V)) : Fraction C V :=
  ⟨fun i v => z (yKey i v),fun i e => z (xKey i e)⟩
def point (q : Fraction C V) (k : Key C V) : Rat :=
  match k.2.2 with
  | none => q.Y k.1 k.2.1
  | some u => q.X k.1 (k.2.1,u)

theorem point_val (q : Fraction C V) : fromPoint (point q)=q := by cases q;rfl

structure Data : Prop where
  labels_full : ∀ i, i ∈ s.labels
  labels_clean : s.labels.Nodup
  vs_full : ∀ v, v ∈ s.vs
  vs_clean : s.vs.Nodup
  root_mem : s.root ∈ s.ports

variable {s}
theorem Data.full (h : s.Data) : ∀ k, k ∈ s.keys := by
  rintro ⟨i,v,t⟩
  refine List.mem_flatMap.mpr ⟨i,h.labels_full _,?_⟩
  cases t with
  | none => exact List.mem_append_left _ (List.mem_map.mpr ⟨v,h.vs_full _,rfl⟩)
  | some t => exact List.mem_append_right _ (List.mem_map.mpr
      ⟨(v,t),in_complete.mpr ⟨h.vs_full _,h.vs_full _⟩,rfl⟩)

theorem Data.clean (h : s.Data) : s.keys.Nodup := by
  have hit (i : C) (e) (m : e ∈ s.keysAt i) : e.1=i := by
    rcases List.mem_append.mp m with a|a <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp a <;> rfl
  apply nodup_flat h.labels_clean
  · intro i
    refine List.nodup_append.mpr ⟨nodup_map_injective h.vs_clean _ ?_,
      nodup_map_injective (simple_edges h.vs_clean) _ ?_,?_⟩
    · intro x y e;exact congrArg (fun z => z.2.1) e
    · rintro ⟨x,y⟩ ⟨u,v⟩ e;simp [xKey] at e;rw [e.1,e.2]
    · intro x h y t e
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp t
      simp [yKey,xKey] at e
  · intro i j u m k
    exact (hit i u m).symm.trans (hit j u k)

variable [DecidableEq V] [DecidableEq C] (s)
def rep (v : V) := if v ∈ s.ports then s.root else v
def want (v : V) : Rat := if v ∈ s.ports then 0 else 1
def bound (i : C) (v : V) : Rat := if s.eligible i v then 1 else 0
def charge (i : C) : LP.Row (Key C V) :=
  (s.edges.map (fun e => (xKey i e,s.cost e)),s.budget i)
def supply (v : V) (a : Rat) : LP.Row (Key C V) :=
  (s.labels.map (fun i => (yKey i v,a)),a*s.want v)
def allow (i : C) (v : V) : LP.Row (Key C V) :=
  ([(yKey i v,1)],s.bound i v)

def rows : List (LP.Row (Key C V)) :=
  s.labels.map s.charge ++
    s.vs.flatMap (fun v => s.supply v 1::s.supply v (-1)::s.labels.map (fun i => s.allow i v))

def link (i : C) (e : Key C V) :=
  if e.1=i then
    match e.2.2 with
    | none => (s.root,s.root)
    | some v => (s.rep e.2.1,s.rep v)
  else (s.root,s.root)
def query (i : C) (v : V) : LP.Demand V (Key C V) :=
  ⟨v,s.root,yKey i v,s.link i⟩
def others := s.vs.filter (fun v => decide (v ∉ s.ports))
def cuts := s.labels.flatMap fun i => s.others.map (s.query i)
def answer := LP.solveCuts s.vs s.keys s.rows s.cuts (yKey s.seed s.root) 2
def solve := s.answer.map (fun t => fromPoint (Stored.lookup 0 t))

structure Valid (q : Fraction C V) : Prop where
  resp : ∀ i v, 0 ≤ q.Y i v ∧ q.Y i v ≤ s.bound i v
  complete : ∀ v, sumOn s.labels (fun i => q.Y i v) = s.want v
  capacity : ∀ i e, 0 ≤ q.X i e ∧ q.X i e ≤ 2
  price : ∀ i, pay s.edges (q.X i) s.cost ≤ s.budget i
  rooted : ∀ i (S : V → Bool), (∀ x ∈ s.ports, S x=false) → ∀ v, S v=true →
    2*q.Y i v ≤ boundary s.edges (q.X i) S

variable {s}
theorem Data.model (h : s.Data) : LP.Clean s.vs s.keys s.cuts := by
  refine ⟨h.vs_full,h.full,h.clean,?_⟩
  intro d k
  obtain ⟨i,_,e⟩ := List.mem_flatMap.mp k
  obtain ⟨v,t,rfl⟩ := List.mem_map.mp e
  have p := of_decide_eq_true (List.mem_filter.mp t).2
  exact fun (q : v=s.root) => p (q.symm ▸ h.root_mem)

end System
end Offline2087.Color
