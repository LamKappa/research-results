import Candidate.Offline2087.Circulation
import Candidate.Offline2087.Timely
import Candidate.Offline2087.LayerBound
/-! The same row extension also applies to a circulation that need
not split each arc equally between the two directions. -/
namespace Offline2087.Channel.Layers
open OnlineRTSP OnlineRTSP.Network Offer Distribution

variable {V : Type} [DecidableEq V] (L : Layers V)
structure Balanced : Prop extends L.Good where
  single : L.ports=[L.root]
  net : ∀ s ∈ L.slots, Split.Conserves L.vs (L.price s)

def out (s : Slot) (l : List Slot) (t : Table (Tape V)) :=
  Split.extend L.vs L.root (L.base (s::l)) t (L.target (s::l)) (L.demand s) (L.price s)
def next (s : Slot) (l : List Slot) (t : Table (Tape V)) :=
  Distribution.map (Channel.append L.vs s) (L.out s l t)
def direct : List Slot → Table (Tape V)
  | [] => [([],1)]
  | s::l => L.next s l (direct l)

variable {L} {l pre : List Slot} {s : Slot} {t : Table (Tape V)}

theorem Balanced.valid (h : L.Balanced) (m : s ∈ L.slots) :
    Split.Valid L.vs L.root (L.price s) (L.demand s) := by
  have c := (h.net _ m).net h.clean h.full
  have low (S : V → Bool) (k : S L.root=false) (x : V) (p : S x=true) :
      L.demand s x ≤ Split.cut L.vs (L.price s) S := by
    have a := h.cuts s m S (fun y v => by rw [h.single] at v;rw [List.mem_singleton.mp v];exact k) x p
    rw [←Split.undirected_eq,Split.mirror,←c] at a
    grind
  refine ⟨h.full,h.clean,h.nonneg _ m,c,?_⟩
  intro S x u
  cases b : S L.root with
  | false => exact low S b _ (by grind)
  | true => rw [c];exact low _ (by simp [Split.flip,b]) _ (by unfold Split.flip;grind)

theorem Balanced.step (h : L.Balanced) (a : Campaign L l t) (e : L.slots=pre++s::l) :
    Split.Inputs L.vs L.root (L.base (s::l)) t (L.target (s::l)) (L.demand s) (L.price s) := by
  have k := a.input h.toGood e
  exact ⟨h.valid (by rw [e];exact List.mem_append_right _ (.head _)),k.norm,k.home,k.cap,k.needs⟩

theorem Balanced.loop (h : L.Balanced) (e : L.slots=pre++l) :
    Campaign L l (L.direct l) := by
  induction l generalizing pre with
  | nil => exact h.toGood.campaign e
  | cons s l ih =>
    have a := ih (pre:=pre++[s]) (by rw [e,List.append_assoc,List.singleton_append])
    obtain ⟨good,growth,covered⟩ := (h.step a e).result
    rw [direct]
    refine ⟨map_valid good.norm _,?_,?_⟩
    · intro v;rw [Split.source,next,map_mass]
      have q : (fun r : Split.Entry (Tape V) V => L.base (s::l)
          (Channel.append L.vs s r) v)=Split.hits (L.base (s::l)) v :=
        funext (fun r => L.membership L.vs s (s::l) r v)
      rw [q];exact covered v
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
      exact h.toGood.extend_routed e (id.symm ▸ a₀.1) (id.symm ▸ a₀.2) z (good.rooted _ n)
end Offline2087.Channel.Layers
