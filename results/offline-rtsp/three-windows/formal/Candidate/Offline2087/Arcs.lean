import Candidate.Offline2087.DualStep

/-! Appendix B. A physical ordered arc is always the pair (tail,head).
The row extension never spends two copies of one ordered capacity. -/
namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network Quota
variable {V : Type}
abbrev Cap (V : Type) := Edge V → Rat
def flip (u : Side V) : Side V := fun x => !(u x)
def cross (S : Side V) (e : Edge V) := (S e.1 ^^ S e.2)
def exits (S : Side V) (e : Edge V) := (S e.1 && !(S e.2))
def emit (S : Side V) (e : Edge V) (v : Rat) := if exits S e then v else 0
def across (S : Side V) (e : Edge V) (v : Rat) := if cross S e then v else 0
def cut (vs : List V) (z : Cap V) (S : Side V) :=
  sumOn (Network.complete vs) (fun e => emit S e (z e))
def undirected (vs : List V) (z : Cap V) (S : Side V) :=
  sumOn (Network.complete vs) (fun e => across S e (z e))
def balanced (vs : List V) (z : Cap V) := ∀ S, cut vs z S=cut vs z (flip S)
def feasible (vs : List V) (o : V) (z : Cap V) (r : V → Rat) :=
  ∀ S : Side V, ∀ v, S v≠S o → r v ≤ cut vs z S

structure Valid (vs : List V) (o : V) (z : Cap V) (r : V → Rat) : Prop where
  full : ∀ v, v ∈ vs
  clean : vs.Nodup
  nn : ∀ e, 0 ≤ z e
  symmetric : balanced vs z
  demand : feasible vs o z r

def Tight (vs : List V) (o : V) (z : Cap V) (r : V → Rat) (S : Side V) :=
  ∃ v, S v≠S o ∧ cut vs z S=r v

variable {vs : List V} {o : V} {z : Cap V} {r : V → Rat} {S T : Side V}

theorem mirror (vs : List V) (z : Cap V) (S : Side V) :
    undirected vs z S=cut vs z S+cut vs z (flip S) := by
  unfold undirected cut;rw [←sumOn_add]
  apply sumOn_congr;intro e _
  unfold across emit exits flip cross
  cases S e.1 <;> cases S e.2 <;> simp <;> grind

theorem Valid.twice (h : Valid vs o z r) (S : Side V) :
    undirected vs z S=2*cut vs z S := by rw [mirror,←h.symmetric];grind

theorem cut_nn (h : ∀ e, 0 ≤ z e) (vs : List V) (S : Side V) : 0 ≤ cut vs z S := by
  apply nn_sum;intro e _
  unfold emit;split
  · exact h e
  · exact Rat.le_refl

theorem arc_le (h : ∀ e, 0 ≤ z e) (full : ∀ v, v ∈ vs)
    {a b : V} (u : S a=true) (w : S b=false) : z (a,b) ≤ cut vs z S := by
  have nn (e : Edge V) (_ : e ∈ Network.complete vs) : 0 ≤ emit S e (z e) := by
    unfold emit;split
    · exact h _
    · exact Rat.le_refl
  have t := Payment.member_le nn (show (a,b) ∈ Network.complete vs from
    in_complete.mpr ⟨full _,full _⟩)
  have e : emit S (a,b) (z (a,b))=z (a,b) := by simp [emit,exits,u,w]
  rwa [e] at t

theorem submodular {vs : List V} (h : ∀ e, 0 ≤ z e) (S T : Side V) :
    cut vs z (meet S T)+cut vs z (join S T) ≤ cut vs z S + cut vs z T := by
  unfold cut;rw [←sumOn_add,←sumOn_add]
  apply sumOn_mono;intro e _
  have := h e
  unfold emit exits meet join
  cases S e.1 <;> cases S e.2 <;> cases T e.1 <;> cases T e.2 <;>
    simp only [Bool.false_and,Bool.true_and,Bool.false_or,Bool.true_or,Bool.not_true,
      Bool.not_false,Bool.false_eq_true,ite_false,ite_true] <;> grind

theorem strict_difference (h : Valid vs o z r) {a b : V} (p : 0 < z (a,b))
    (u : S a=true) (v : S b=false) (w : T a=true) (t : T b=false) :
    cut vs z (Growth.except S T) + cut vs z (Growth.except T S) < cut vs z S+cut vs z T := by
  let gap := fun e => across S e (z e) + across T e (z e)
      + (-1)*across (Growth.except S T) e (z e) + (-1)*across (Growth.except T S) e (z e)
  have one (e) (_ : e ∈ Network.complete vs) : 0 ≤ gap e := by
    have := h.nn e
    unfold gap across cross Growth.except
    cases S e.1 <;> cases S e.2 <;> cases T e.1 <;> cases T e.2 <;>
      simp <;> grind
  have q := Payment.member_le one (show (a,b) ∈ Network.complete vs from
    in_complete.mpr ⟨h.full _,h.full _⟩)
  have e : gap (a,b) = 2*z (a,b) := by
    simp [gap,across,cross,Growth.except,u,v,w,t];grind
  have id : sumOn (Network.complete vs) gap =
      undirected vs z S+undirected vs z T+(-1)*undirected vs z (Growth.except S T)+
      (-1)*undirected vs z (Growth.except T S) := by
    unfold gap undirected
    rw [sumOn_add,sumOn_add,sumOn_add,sum_left,sum_left]
  rw [e,id,h.twice,h.twice,h.twice,h.twice] at q
  grind

theorem paired_witness {v w : V} (a : S v≠S o) (b : T w≠T o) :
    (meet S T v≠meet S T o ∧ join S T w≠join S T o) ∨
    (meet S T w≠meet S T o ∧ join S T v≠join S T o) ∨
    (Growth.except S T v≠Growth.except S T o ∧ Growth.except T S w≠Growth.except T S o) ∨
    (Growth.except S T w≠Growth.except S T o ∧ Growth.except T S v≠Growth.except T S o) := by
  unfold meet join Growth.except
  grind

theorem tight_union (h : Valid vs o z r) {a b : V} (p : 0 < z (a,b))
    (u : S a=true) (v : S b=false) (w : T a=true) (t : T b=false)
    (l : Tight vs o z r S) (m : Tight vs o z r T) : Tight vs o z r (join S T) := by
  obtain ⟨x,f,e⟩ := l
  obtain ⟨y,k,j⟩ := m
  have small := strict_difference h p u v w t
  have s := submodular (vs:=vs) h.nn S T
  rcases paired_witness f k with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · have := h.demand _ _ a;have := h.demand _ _ b
    exact ⟨y,b,by grind⟩
  · have := h.demand _ _ a;have := h.demand _ _ b
    exact ⟨x,b,by grind⟩
  · have := h.demand _ _ a;have := h.demand _ _ b;grind
  · have := h.demand _ _ a;have := h.demand _ _ b;grind
end Offline2087.Split
