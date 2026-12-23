import Candidate.UniformAward
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
variable {s : Record16} {c0 : Cash} {gain : Halves} {act : Action} {q : Point}
  {f0 : Index→Rule} {b0 : Rule} {k k' : Index} {alpha0 : Rat} {forest : Bool} {card : Nat}
  {table0 : List Row} {read0 : Rat} {u0 : Test} {sel : Index → Bool}

theorem paid_every (s : Record16) (c0 : Cash) (f0 : Index→Rule)
    (all : ∀ i,(f0 i).2.2.2=true) (R : total s.remain=s.R)
    (time : total (fun i => (billAt s c0 i (f0 i)).bid)=u0.useTime)
    (loss : total (fun i => (billAt s c0 i (f0 i)).loss)=u0.loss)
    (n : u0.N=s.R-u0.useTime+u0.loss) :
    Balanced s c0 f0 u0 := by
  refine ⟨time,loss,?_⟩
  have e (i) : (billAt s c0 i (f0 i)).initial=s.remain i-(billAt s c0 i (f0 i)).bid+
      (billAt s c0 i (f0 i)).loss := by
    rw [Lot.initial,ite_eq_left (show (billAt s c0 i (f0 i)).listed=true from all i),Lot.nominal]
    rfl
  simp only [total,e] at *
  grind

def skip : Rule := (0,false,false,true)

theorem no_change (s : Record16) (c0 : Cash) (i : Index) :
    (billAt s c0 i skip).bid=0 ∧ (billAt s c0 i skip).loss=0 ∧
    (billAt s c0 i skip).initial=s.remain i := by
  have r : Refill.rate 0=0 := by decide +kernel
  simp only [skip,billAt,Lot.bid,Lot.before,Lot.rate,Lot.loss,Lot.initial,Lot.listed,Lot.full,
    premium,ideal,r,Bool.false_eq_true,ite_false,ite_true,Rat.zero_mul];grind

theorem Licensed.no_action (h : Licensed m r C) :
    Totalled m r .direct (m.firstCheck r .direct) := by
  apply h.redeem (f:=fun _ => skip)
  · intro i;exact ⟨fun _ _ => rfl,by simp [skip]⟩
  · apply paid_every m.status (m.cashAt r) _ (fun _ => rfl) h.sum_ready
    · change total _=0
      simp only [total,(no_change ..).1,Rat.add_zero]
    · change total _=0
      simp only [total,(no_change ..).2.1,Rat.add_zero]
    · change m.status.R=m.status.R-0+0;grind

def common (forest : Bool) (q : Point) (i : Index) : Rule :=
  (q i,forest && decide (0<q i ∧ q i<1),false,true)

theorem bulk_ledger (R : total s.remain=s.R) (f : Bool) (q : Point) (c0 : Cash) :
    Balanced s c0 (common f q) (regularTest s (dot q s.remain) (bulkCharge s c0 f q)) := by
  apply paid_every _ _ _ (fun _ => rfl) R
  · rfl
  · rfl
  · rfl

theorem Licensed.bulk (h : Licensed m r C) (f : Bool) (q : Point) :
    Totalled m r (.bulk f q) (m.firstCheck r (.bulk f q)) := by
  exact h.redeem (f:=common f q)
    (fun _ => ⟨fun _ _ => rfl,by simp [common]⟩)
    (bulk_ledger h.sum_ready f q (m.cashAt r))

end OnlineRTSP.Advance.Dock

