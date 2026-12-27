import Candidate.Offline2087.CombineArc
import Candidate.Offline2087.Translation

namespace Offline2087.Channel
open OnlineRTSP OnlineRTSP.Network Offer
open Distribution
variable {V : Type}
abbrev Tape (V : Type) := List (ArcId V)

structure Layers (V : Type) where
  vs : List V
  ports : List V
  root : V
  slots : List Slot
  demand : Slot → V → Rat
  price : Slot → Edge V → Rat
  need : V → Nat
  actual : Slot → V → Bool

variable [DecidableEq V]
def addr (vs : List V) (s : Slot) (e : Edge V) : ArcId V :=
  if forward vs e then (s,e,false) else (s,rev e,true)

theorem direction (vs : List V) (s : Slot) (e : Edge V) : orient (addr vs s e)=e := by
  unfold addr;split <;> rfl
theorem time (vs : List V) (s : Slot) (e : Edge V) : (addr vs s e).1=s := by
  unfold addr;split <;> rfl

def entered (a : Tape V) (v : V) := a.any (fun i => decide ((orient i).2=v))
def uses (a : Tape V) (v : V) := ∃ i ∈ a, (orient i).2=v
theorem enters (a : Tape V) (v : V) : entered a v=true ↔ uses a v := by
  simp only [entered,List.any_eq_true,decide_eq_true_eq,uses]

def append (vs : List V) (s : Slot) (v : Split.Entry (Tape V) V) :=
  v.2.map (addr vs s) ++ v.1
def incoming (id : ArcId V) (a : Tape V) := decide (id ∈ a)

namespace Layers
variable (L : Layers V)
def rootAt (l : List Slot) (v : V) := decide (v ∈ L.ports) || l.any (fun s => L.actual s v)
def base (l : List Slot) (a : Tape V) (v : V) := L.rootAt l v || entered a v
def target (l : List Slot) (v : V) := sumOn l (fun s => L.demand s v)
def directed (s : Slot) := load L.ports (L.price s)
def extend (s : Slot) (l : List Slot) (t : Distribution.Table (Tape V)) :=
  Split.extend L.vs L.root (L.base (s::l)) t (L.target (s::l)) (L.demand s) (L.directed s)
def produce (s : Slot) (l : List Slot) (t : Distribution.Table (Tape V)) :=
  Distribution.map (append L.vs s) (L.extend s l t)

def make : List Slot → Distribution.Table (Tape V)
  | [] => [([],1)]
  | s::l => L.produce s l (make l)

def all := L.make L.slots

structure Good : Prop where
  full : ∀ v, v ∈ L.vs
  clean : L.vs.Nodup
  first : L.root ∈ L.ports
  free : L.slots.Nodup
  rank : L.slots.Pairwise (fun u v => u.number ≤ v.number)
  nonneg : ∀ s ∈ L.slots, ∀ e, 0 ≤ L.price s e
  demand : ∀ s ∈ L.slots, ∀ v, 0 ≤ L.demand s v ∧ L.demand s v ≤ 1
  sum : ∀ v, L.target L.slots v = if v∈L.ports then 0 else 1
  order : ∀ s ∈ L.slots, ∀ v, 0<L.demand s v → L.need v ≤ s.number
  cuts : ∀ s ∈ L.slots, ∀ S : V → Bool, (∀ v ∈ L.ports, S v=false) →
    ∀ v, S v=true → 2*L.demand s v ≤ boundary (Network.complete L.vs) (L.price s) S

variable {L} {s : Slot} {t : Table (Tape V)} {l : List Slot}

theorem Good.network (h : L.Good) (v : s ∈ L.slots) :
    Split.Valid L.vs L.root (L.directed s) (L.demand s) := by
  have n := load_nn L.ports (L.price s) (h.nonneg s v)
  have sym := balanced (load_symm L.ports (L.price s)) L.vs
  have high (S : V → Bool) (no : S L.root=false) (x : V) (m : S x=true) :
      L.demand s x ≤ Split.cut L.vs (L.directed s) S := by
    by_cases k : ∃ y ∈ L.ports, S y=true
    · obtain ⟨y,c,t⟩ := k
      have a := Split.arc_le n h.full t no
      have b : 1 ≤ L.directed s (y,L.root) := by
        have d := h.nonneg _ v (y,L.root)
        have e := h.nonneg _ v (rev (y,L.root))
        have q : bridge L.ports (y,L.root)=1 := ite_eq_left ⟨c,h.first⟩
        unfold directed load;rw [q];grind
      exact Rat.le_trans (h.demand _ v x).2 (Rat.le_trans b a)
    · have z := h.cuts s v S (fun a m => by have := fun t => k ⟨a,m,t⟩;grind) x m
      exact Rat.le_of_mul_le_mul_left (Rat.le_trans z (unrooted L.vs L.ports _ S)) (by decide)
  refine ⟨h.full,h.clean,n,sym,?_⟩
  intro S x q
  by_cases k : S L.root=false
  · exact high S k x (by grind)
  · unfold directed
    rw [sym]
    exact high _ (by unfold Split.flip;grind) _ (by unfold Split.flip;grind)

theorem Good.subtotal (h : L.Good) (k : l.Sublist L.slots) (v : V) : L.target l v ≤ 1 := by
  let f := fun s => L.demand s v
  have z := Quota.sum_subset (w:=f) (h.free.sublist k) k.subset
    (fun i m => (h.demand i m v).1)
  change L.target l v ≤ L.target L.slots v at z
  rw [h.sum] at z;split at z <;> grind

theorem membership (L : Layers V) (vs : List V) (s : Slot) (l : List Slot)
    (r : Split.Entry (Tape V) V) (v : V) :
    L.base l (append vs s r) v=Split.hits (L.base l) v r := by
  apply Bool.eq_iff_iff.mpr
  simp only [base,append,Split.hits,Split.reached,List.any_eq_true,entered,
    List.any_append,Bool.or_eq_true,decide_eq_true_eq,List.any_map,Function.comp_apply,direction]
  grind

theorem Good.inputs (h : L.Good) (k : (s::l).Sublist L.slots)
    (n : normalized t) (cov : ∀ v, L.target l v ≤ Split.source (L.base l) t v) :
    Split.Inputs L.vs L.root (L.base (s::l)) t (L.target (s::l)) (L.demand s) (L.directed s) := by
  refine ⟨h.network (k.subset (.head _)),n,?_,h.subtotal k,?_⟩
  · unfold Split.source Distribution.mass
    apply Eq.trans _ n.2
    apply sumOn_congr;intro w _
    have a : L.base (s::l) w.1 L.root=true := by simp [base,rootAt,h.first]
    exact ite_eq_left a
  · intro v _
    have m : Split.source (L.base l) t v ≤ Split.source (L.base (s::l)) t v := by
      apply sumOn_mono;intro x q
      have u := n.1 x q
      simp only [base,rootAt,List.any_cons];grind
    have q := cov v
    change L.demand s v+L.target l v ≤ _
    grind

end Layers
end Offline2087.Channel
