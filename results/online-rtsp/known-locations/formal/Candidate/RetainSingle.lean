import Candidate.ConstantRates
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
variable {s : Record16} {c0 : Cash} {gain : Halves} {act : Action} {q : Point}
  {f0 : Index→Rule} {b0 : Rule} {k k' : Index} {alpha0 : Rat} {forest : Bool} {card : Nat}
  {table0 : List Row} {read0 : Rat} {u0 : Test} {sel : Index → Bool}

def keptStyle (sel : Index→Bool) (q : Point) (i : Index) : Rule := (q i,false,false,sel i)

theorem keep_ledger {req : Request} (a : SetAside req sel q) (s : Record16)
    (p : Cash) (w : Bool) :
    Balanced s p (keptStyle sel q) (keepTest s p w sel q) := by
  refine ⟨rfl,?_,?_⟩
  · change total _=bulkCharge s p false q
    rfl
  · change total _=onLength sel s
    apply congrArg total
    funext i
    cases hi : sel i
    · simp [billAt,keptStyle,Lot.initial,Lot.listed,hi]
    · have x := (a.2 i hi).2
      simp only [Lot.initial,billAt,keptStyle,Lot.listed,hi,ite_true,Lot.full,Lot.loss,Lot.before,Lot.rate,
        ideal,x,premium,Bool.false_eq_true,ite_false,show Refill.rate 0=0 by decide +kernel,Rat.zero_mul]
      grind

theorem Licensed.keep (h : Licensed m r C) (a : SetAside m.requests sel q) (w : Bool) :
    Totalled m r (.keep w sel q) (m.firstCheck r (.keep w sel q)) := by
  exact h.redeem (f:=keptStyle sel q) (fun _ => ⟨fun _ _ => rfl,by simp [keptStyle]⟩)
    (keep_ledger a m.status (m.cashAt r) w)

def mixedStyle (n : Nat) (k : Index) (q : Rat) (f : Bool) (j : Index) : Rule :=
  (if j=k then q else if j.val<n then 0 else 1,decide (j=k) && f,false,inner n j)

def lossAt (s : Record16) (p : Cash) (k : Index) (q : Rat) (f : Bool) :=
  (partPrice k q f).value s p

theorem part_eval (s : Record16) (p : Cash) (k : Index) (q : Rat) (f : Bool) :
    (billAt s p k (q,f,false,true)).loss=lossAt s p k q f := by
  cases f
  · change Refill.rate q*p.old k=(oldTrial k q).value s p
    rw [oldTrial,fee_times,fee_feature];rfl
  · exact (install_value ..).symm

theorem sum_hold (s : Record16) (p : Cash) (n : Nat) :
    total (fun i => if outside n i then 3/2*p.old i else 0)=(bigPrice n).value s p := by
  rw [bigPrice,fee_times,fee_sum]
  let f := fun i => (if outside n i then feature (.old i) else zeroFee).value s p
  have t : 3/2*total f=total (fun i => 3/2*f i) := by unfold total;grind
  rw [t]
  apply congrArg total;funext i
  unfold f
  split
  · rw [fee_feature];rfl
  · rw [fee_zero,Rat.mul_zero]

theorem mix_item (s : Record16) (p : Cash) (i : Index) (q : Rat) (f : Bool)
    {n : Nat} (small : i.val<n) (j : Index) :
    let z := billAt s p j (mixedStyle n i q f j)
    z.bid=(if outside n j then s.remain j else 0)+(if j=i then q*s.remain i else 0) ∧
    z.loss=(if outside n j then 3/2*p.old j else 0)+(if j=i then lossAt s p i q f else 0) ∧
    z.initial=(if inner n j then s.remain j else 0)+
      (if j=i then lossAt s p i q f-q*s.remain i else 0) := by
  intro z
  by_cases e : j=i
  · subst j
    have a : mixedStyle n i q f i=(q,f,false,true) := by simp [mixedStyle,inner,small]
    have v : outside n i=false := by simp [outside];omega
    have u : inner n i=true := by simp [inner,small]
    have t : z.loss=lossAt s p i q f := by unfold z;rw [a,part_eval]
    have h : z.bid=q*s.remain i := by unfold z;rw [a];rfl
    have k : z.initial=s.remain i-z.bid+z.loss := by
      unfold z;rw [a,Lot.initial,ite_eq_left (by rfl),Lot.nominal];rfl
    simp only [v,u,ite_true,ite_false,Bool.false_eq_true,k,h,t]
    grind
  · by_cases p0 : j.val<n
    · have h : z=billAt s p j skip := by simp [z,mixedStyle,skip,inner,e,p0]
      have y := no_change s p j
      rw [h];simp only [y.1,y.2.1,y.2.2,inner,outside,decide_eq_true_eq];grind
    · have h : z=billAt s p j (1,false,false,false) := by simp [z,mixedStyle,inner,e,p0]
      rw [h]
      have k : n≤j.val := by omega
      simp only [Lot.initial,Lot.loss,Lot.bid,Lot.listed,Lot.rate,Lot.before,billAt,premium,
        Bool.false_eq_true,ite_false,show Refill.rate 1=3/2 by decide +kernel,
        inner,outside,decide_eq_true_eq,ite_eq_left k,ite_eq_right p0,ite_eq_right e]
      grind

end OnlineRTSP.Advance.Dock

