import Candidate.Offline2087.CombineArc
namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network Quota
variable {V : Type} [DecidableEq V]

def priceTo (a : V) (e : Edge V) := bit (decide (e.2=a))-bit (decide (e.1=a))
def charge (S : V → Bool) (e : Edge V) := bit (S e.2)-bit (S e.1)
def Conserves (vs : List V) (z : Cap V) :=
  ∀ v, sumOn (Network.complete vs) (fun e => z e*priceTo v e)=0

theorem charge_sum {vs : List V} (nd : vs.Nodup) (all : ∀ v, v ∈ vs)
    (S : V → Bool) (e : Edge V) :
    sumOn vs (fun v => priceTo v e*bit (S v))=charge S e := by
  have h (v) : priceTo v e*bit (S v) =
      (if e.2=v then bit (S v) else 0)+(-1)*(if e.1=v then bit (S v) else 0) := by
    unfold priceTo bit;simp only [decide_eq_true_eq];split <;> grind
  simp only [h,sumOn_add,sum_left,Payment.sum_one nd (all e.2),Payment.sum_one nd (all e.1)]
  unfold charge;grind

theorem Conserves.net {vs : List V} {z : Cap V}
    (b : Conserves vs z) (nd : vs.Nodup) (all : ∀ v, v ∈ vs) : balanced vs z := by
  intro S
  let g := Network.complete vs
  have r : sumOn g (fun e => z e*charge S e)=0 := by
    have first :
        sumOn g (fun e => z e*charge S e)=
        sumOn g (fun e => sumOn vs (fun v => z e*priceTo v e*bit (S v))) := by
      apply sumOn_congr;intro e _
      simp only [Rat.mul_assoc,sum_left,charge_sum nd all]
    rw [first,commute g vs (fun e v => z e*priceTo v e*bit (S v))]
    apply Eq.trans _ (all_zero vs)
    exact sumOn_congr _ (fun v _ => by unfold g;rw [sum_scale,b v,Rat.zero_mul])
  have t : cut vs z (flip S)=cut vs z S+sumOn g (fun e => z e*charge S e) := by
    unfold cut g;rw [←sumOn_add]
    apply sumOn_congr;intro e _
    unfold emit exits flip charge bit
    cases S e.1 <;> cases S e.2 <;> simp <;> grind
  rw [t,r,Rat.add_zero]

omit [DecidableEq V] in
theorem undirected_eq (vs : List V) (z : Cap V) (S : Side V) :
    undirected vs z S=boundary (Network.complete vs) z S := by
  apply sumOn_congr;intro e _
  unfold across cross edgeCut;grind

end Offline2087.Split
