import Candidate.ConstantRates
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
variable {s : Record16} {c0 : Cash} {gain : Halves} {act : Action} {q : Point}
  {f0 : Index→Rule} {b0 : Rule} {k k' : Index} {alpha0 : Rat} {forest : Bool} {card : Nat}
  {table0 : List Row} {read0 : Rat} {u0 : Test} {sel : Index → Bool}

def solo (k : Index) (b : Rule) := fun j : Index => if j=k then b else skip

theorem singled (f : Index→Rule→Rat) (zero : ∀ i,f i skip=0) (k : Index) (b : Rule) :
    total (fun i => f i (solo k b i))=f k b := by
  have e : (fun i => f i (solo k b i))=put zeroP k (f k b) := by
    funext i
    by_cases m : i=k
    · subst i;simp [solo,put]
    · simp [solo,put,m,zero,zeroP]
  rw [e,total_put];simp only [total,zeroP];grind

theorem one_ledger (R : total s.remain=s.R) (keep : b0.2.2.2=true)
    (p : (billAt s c0 k b0).bid=u0.useTime) (v : (billAt s c0 k b0).loss=u0.loss)
    (n : u0.N=s.R-u0.useTime+u0.loss) :
    Balanced s c0 (solo k b0) u0 := by
  apply paid_every _ _ _ _ R _ _ n
  · intro i;unfold solo;split
    · exact keep
    · rfl
  · exact (singled (fun i b => (billAt s c0 i b).bid) (fun _ => (no_change ..).1) k b0).trans p
  · exact (singled (fun i b => (billAt s c0 i b).loss) (fun _ => (no_change ..).2.1) k b0).trans v

theorem Licensed.measured (h : Licensed m r C) (p : k.val∈m.order) (q : Rat) :
    Totalled m r (.measured k q) (m.firstCheck r (.measured k q)) := by
  apply h.redeem (f:=solo k (q,false,true,true))
  · intro i
    by_cases a : i=k
    · subst i;exact ⟨by simp [trialRule,solo],fun _ => p⟩
    · simp [solo,trialRule,a,skip]
  · exact one_ledger (k:=k) h.sum_ready rfl rfl rfl rfl

theorem Licensed.front (h : Licensed m r C) (p : k.val∈m.order)
    (l : List Row) (j : Index) (q : Rat) (f : Bool) :
    Totalled m r (.front l k j q f) (m.firstCheck r (.front l k j q f)) := by
  apply h.redeem (f:=solo k (q,f,!f,true))
  · intro i
    by_cases a : i=k
    · subst i;exact ⟨by simp [trialRule,solo],fun _ => p⟩
    · simp [solo,trialRule,a,skip]
  · apply one_ledger (k:=k) h.sum_ready rfl rfl _ rfl
    cases f
    · change Refill.rate q*(m.cashAt r).live k=(liveTrial k q).value m.status (m.cashAt r)
      rw [liveTrial,fee_times,fee_feature];rfl
    · change installed m.status (m.cashAt r) k q=(graft k q).value m.status (m.cashAt r)
      rw [install_value]

end OnlineRTSP.Advance.Dock

