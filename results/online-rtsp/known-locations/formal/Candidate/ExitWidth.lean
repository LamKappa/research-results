import Candidate.StageWidth
namespace OnlineRTSP.Listing
open Enclose Network
variable {R b H r W p h X w q E B S D K a T Z u v G U : Rat}
variable {i j n : Nat} {flat : Bool} {c : Code}

variable {N M L : Nat} {T0 : Rat}
variable {V : Type} [DecidableEq V] {d : Network.Space V} {pool vs left : List V} {o : V}
    {π π' : V → Rat} {time now : Rat} {l : Journal} {z : Refill.Payment V}
    {out alt : Output V} {m : Bool} {g : Book} {fuel : Nat}

theorem Scale.departing (v : Scale d pool M) (st : Refill.Standing pool vs left o)
    (cur : Refill.OfferOK r q a U T) (π : V → Rat) (time : Rat) :
    let y := Refill.depart d pool o left q a r π time
    RecordedSize time (stepCap*(M+width r+width q+width a)) y ∧
      Refill.Closed d o left π time y.1 := by
  by_cases h : a=0
  · subst a
    have j := (Refill.direct_commit st d cur π time).executed
    refine ⟨?_,j⟩
    rw [Refill.depart,ite_eq_left rfl] at j ⊢
    refine ⟨Nat.le_trans (v.duration st j) ?_,by intro x k;contradiction⟩
    have := width_mul q r;have := v.large
    rw [show stepCap=1329227995784915872903807060280344576 by decide +kernel];omega
  · refine ⟨?_,(Refill.staged_commit st d cur h π time).executed⟩
    rw [Refill.depart,ite_eq_right h];exact v.stages st cur h π time

theorem maxWidth (l : List Rat) (x : Rat) (k : width x≤N) (w : ∀ y∈l, width y≤N) :
    width (l.foldr max x)≤N := by
  induction l with
  | nil => exact k
  | cons y l ih =>
    rw [List.foldr_cons]
    exact Nat.le_trans (width_max ..) (Nat.max_le.mpr
      ⟨w _ (.head _),ih (fun z a => w _ (.tail _ a))⟩)

theorem credit_width {L : List Refill.Check} (l : ∀ x ∈ L, width x.1+width x.2.2≤M)
    (S H w : Rat) :
    width (Refill.keepCredit H S w L) ≤ width H+width w+width S+M+4 := by
  rw [Refill.keepCredit]
  apply maxWidth
  · have := width_max 0 (H+w-S)
    have := width_add H w;have := width_sub (H+w) S;have := rat_limits.1;omega
  · intro x m
    obtain ⟨x,e,rfl⟩ := List.mem_map.mp m
    have := l x e;have := width_add x.1 x.2.2;have := width_sub (x.1+x.2.2) S;omega

def actionCap : Nat := 2^124
def unitSize (M : Nat) (r q a : Rat) := actionCap*(M+width r+width q+width a)

theorem Scale.outgoing (v : Scale d pool M) (st : Refill.Standing pool vs left o)
    (cur : Refill.OfferOK r q a U T) (π : V → Rat) (time H : Rat) :
    let z := Refill.follow d pool o left false q a r H π time
    let u := unitSize M r q a
    width z.1.1.1≤width time+u ∧ width z.2.2≤width H+u := by
  have ⟨⟨i,j⟩,c⟩ := v.departing st cur π time
  let w := Refill.quote d pool o left π time
  have clock := v.padded st c
  have f := credit_width j (q*r) H (min w r)
  have cap : width w ≤ M := v.prices ..
  have := width_mul q r;have := width_min w r;have := v.large
  let t := Refill.depart d pool o left q a r π time
  change width (Refill.finishHere d o π t.1).1≤width time+unitSize M r q a ∧
    width (Refill.keepCredit H (q*r) (min w r) t.2)≤width H+unitSize M r q a
  unfold t unitSize
  unfold stepCap at i f;unfold actionCap
  omega

theorem save_width (q r W : Rat) :
    width (Refill.saving q r W)≤2*width q+2*width r+width W+10 := by
  have := width_mul q r
  have := width_mul 2 q;have := width_add q (1/2)
  have j := width_min (2*q) (q+1/2)
  change width (Refill.rate q)≤_ at j
  have := width_min W r;have := width_mul (Refill.rate q) (min W r)
  have := width_sub (q*r) (Refill.rate q*min W r)
  obtain ⟨k,_,u,_,_,z⟩ := rat_limits
  apply Nat.le_trans (width_max 0 (q*r-Refill.rate q*min W r));omega

theorem Scale.retaining (v : Scale d pool M) (st : Refill.Standing pool vs left o)
    (cur : Refill.OfferOK r q a U T) (π : V → Rat) (time H : Rat) :
    let z := Refill.follow d pool o left true q a r H π time
    width z.1.1.1≤width time+width q+width r+M+1 ∧
      width z.2.1≤2*width q+2*width r+M+10 := by
  have act := (Refill.payment st d cur π time H true).real
  simp only [Refill.follow,ite_true] at act ⊢
  refine ⟨Nat.le_trans (v.duration st act) ?_,Nat.le_trans (save_width ..) ?_⟩
  · have := width_mul q r;omega
  · have := v.prices o left π time;omega

end OnlineRTSP.Listing

