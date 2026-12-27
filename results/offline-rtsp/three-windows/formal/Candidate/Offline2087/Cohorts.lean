import Candidate.Offline2087.RowLabels
namespace Offline2087.Channel.Layers
open OnlineRTSP OnlineRTSP.Network Offer Distribution
variable {V : Type} [DecidableEq V] {L : Layers V} {s : Slot} {l pre : List Slot}
    {t : Table (Tape V)}

structure Campaign (L : Layers V) (l : List Slot) (t : Table (Tape V)) : Prop where
  norm : normalized t
  quota : ∀ v, L.target l v ≤ Split.source (L.base l) t v
  rows : ∀ a ∈ t, L.Routed a.1 ∧ InRange a.1 l

theorem Campaign.input (a : Campaign L l t) (h : L.Good) (e : L.slots=pre++s::l) :
    Split.Inputs L.vs L.root (L.base (s::l)) t (L.target (s::l)) (L.demand s) (L.directed s) :=
  h.inputs (by rw [e];exact List.sublist_append_right ..) a.norm a.quota

theorem Campaign.advance (a : Campaign L l t) (h : L.Good) (e : L.slots=pre++s::l) :
    Campaign L (s::l) (L.produce s l t) := by
  obtain ⟨good,growth,covered⟩ := (a.input h e).result
  refine ⟨map_valid good.norm _,?_,?_⟩
  · intro v
    rw [Split.source,produce,map_mass]
    have u : (fun r : Split.Entry (Tape V) V => L.base (s::l)
        (Channel.append L.vs s r) v) = Split.hits (L.base (s::l)) v :=
      funext (fun r => L.membership L.vs s (s::l) r v)
    rw [u];exact covered v
  · intro x m
    obtain ⟨w,n,rfl⟩ := List.mem_map.mp m
    obtain ⟨y,k,same⟩ := growth.lineage w n
    obtain ⟨v,j,rfl⟩ := List.mem_map.mp k
    have id : w.1.1=v.1 := same
    have a₀ := a.rows v j
    have z : ∀ x, L.target l x=1 → L.base l w.1.1 x=true := by
      intro x b;rw [id]
      have p := a.quota x;rw [b] at p
      exact sure a.norm p v j
    exact h.extend_routed e (id.symm ▸ a₀.1) (id.symm ▸ a₀.2) z (good.rooted _ n)

theorem Good.campaign (h : L.Good) (e : L.slots=pre++l) : Campaign L l (L.make l) := by
  induction l generalizing pre with
  | nil =>
    have a : normalized (L.make []) := by
      constructor
      · intro x m;obtain rfl := List.mem_singleton.mp m;exact (by decide : (0:Rat)<1)
      · change (1:Rat)+0=1;rw [Rat.add_zero]
    refine ⟨a,fun v => mass_nn a.1 _,?_⟩
    intro x m;obtain rfl := List.mem_singleton.mp m
    exact ⟨.nil,fun _ m => False.elim (by contradiction)⟩
  | cons s l ih =>
    have k := ih (pre:=pre++[s]) (by rw [e,List.append_assoc,List.singleton_append])
    exact k.advance h e

theorem Good.complete (h : L.Good) (x) (m : x ∈ L.all) (v : V) :
    L.rootAt L.slots v=true ∨ uses x.1 v := by
  have a := h.campaign (pre:=[]) (l:=L.slots) rfl
  by_cases k : v ∈ L.ports
  · exact .inl (by simp [rootAt,k])
  have q := a.quota v
  rw [h.sum,ite_eq_right k] at q
  have z := sure a.norm q x m
  rw [base,Bool.or_eq_true,enters] at z;exact z

theorem support (L : Layers V) (l : List Slot) :
    (L.make l).length ≤ 1+l.length*Split.overhead L.vs := by
  induction l with
  | nil => simp [make]
  | cons s l ih =>
    rw [make,produce,Distribution.map,List.length_map,List.length_cons,Nat.succ_mul]
    exact Nat.le_trans (Split.count ..) (by omega)

theorem fine_make {D : Nat} (h : L.Good) (e : L.slots=pre++l)
    (amount : ∀ s ∈ L.slots, ∀ v, IntegralAt D (L.demand s v))
    (price : ∀ s ∈ L.slots, Split.lattice D (L.directed s)) :
    fine D (L.make l) := by
  induction l generalizing pre with
  | nil =>
    intro v k;obtain rfl := List.mem_singleton.mp k;exact IntegralAt.one _
  | cons s l ih =>
    have sub : s::l ⊆ L.slots := by rw [e];exact fun _ m => List.mem_append_right _ m
    have head := sub (List.mem_cons_self ..)
    have q : L.slots=(pre++[s])++l := by rw [e,List.append_assoc,List.singleton_append]
    have p := h.campaign q
    have data := Split.exact_masses (p.input h e) (ih q) (price _ head)
      (amount _ head) (fun v => IntegralAt.sum (fun u m => amount _ (sub m) v))
    intro x m
    obtain ⟨v,k,rfl⟩ := List.mem_map.mp m
    exact data _ k
end Offline2087.Channel.Layers
