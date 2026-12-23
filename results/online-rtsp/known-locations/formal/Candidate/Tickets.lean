import Candidate.FrontTest
namespace OnlineRTSP.Deterministic

/-- Fully specified batch instruction. A decision may only be taken at
    the depot or at the single named observer. -/
inductive Action where
  | direct
  | child (i : Index) (right : Bool)
  | bulk (forest : Bool) (shares : Point)
  | keep (wide : Bool) (sel : Index → Bool) (shares : Point)
  | mix (wide refined : Bool) (n : Nat) (i : Index) (q : Rat) (forest : Bool)
  | measured (i : Index) (q : Rat)
  | front (table : List Row) (i j : Index) (q : Rat) (forest : Bool)

def Action.stop : Action → Option Index
  | .measured i _ | .front _ i _ _ _ => some i
  | _ => none

/-- Debit for a child action includes its own 3/2-scaled price. -/
structure Halves where
  length : Index → Bool → Rat
  loss : Index → Bool → Rat

def Action.quote (z : Record16) (p : Cash) (child : Halves) (read : Rat) : Action → Test
  | .direct => plainTest z
  | .child i r => regularTest z (child.length i r) (child.loss i r)
  | .bulk f q => regularTest z (dot q z.remain) (bulkCharge z p f q)
  | .keep w s q => keepTest z p w s q
  | .mix w v n i q f => mixTest z p w v n i q f
  | .measured i q => regularTest z (q*z.remain i) (capRate q*p.live i)
  | .front t i j q f => perTest z p read t i j q f

def Action.allowed (z : Record16) (p : Cash) (child : Halves) (read : Rat) (a : Action) :=
  passes z (a.quote z p child read)

theorem big_congr (z : Record16) (p p' : Cash) (e : p.old=p'.old) (n : Nat) :
    (bigPrice n).value z p = (bigPrice n).value z p' := by
  rw [bigPrice,fee_times,fee_times,fee_sum,fee_sum]
  apply congrArg ((3/2 : Rat) * ·)
  apply congrArg total
  funext i
  split
  · simp only [fee_feature,valAt,e]
  · rw [fee_zero,fee_zero]

theorem installed_congr (z : Record16) (p p' : Cash) (e : p.old=p'.old)
    (r : p.reserve=p'.reserve) (i : Index) (q : Rat) :
    installed z p i q = installed z p' i q := by simp only [installed,e,r]

theorem bulk_congr (z : Record16) (p p' : Cash) (e : p.old=p'.old)
    (r : p.reserve=p'.reserve) (f : Bool) (q : Point) :
    bulkCharge z p f q = bulkCharge z p' f q := by simp only [bulkCharge,installed,e,r]

/-- Equality of all quoted data, not just their pass bits. Even when the
    second entrance j is later, its future observation is absent here. -/
theorem Action.observable (z : Record16) (p p' : Cash) (child : Halves)
    (e : p.old=p'.old) (r : p.reserve=p'.reserve) (t t' : Rat) (a : Action)
    (localInfo : ∀ i, a.stop=some i → p.live i=p'.live i ∧ t=t') :
    a.quote z p child t = a.quote z p' child t' := by
  cases a with
  | direct | child => rfl
  | bulk f q => rw [quote,quote,bulk_congr z p p' e r]
  | keep w s q => simp only [quote,keepTest,bulk_congr z p p' e r]
  | mix w v n i q f =>
    have eq : (partPrice i q f).value z p=(partPrice i q f).value z p' := by
      cases f
      · simp only [partPrice,Bool.false_eq_true,ite_false,oldTrial,fee_times,fee_feature,valAt,e]
      · simp only [partPrice,ite_true,install_value,installed_congr z p p' e r]
    simp only [quote,mixTest,big_congr z p p' e,eq]
  | measured i q => rw [quote,quote,(localInfo i rfl).1]
  | front u i j q f =>
    obtain ⟨m,rfl⟩ := localInfo i rfl
    cases f <;>
      simp only [quote,perTest,Bool.false_eq_true,ite_false,ite_true,install_value,
        installed_congr z p p' e r,liveTrial,fee_times,fee_feature,valAt,m]

/-- A line of the impossibility certificate may describe an invariant,
    a test at one location, or the two child tests at the depot. -/
inductive Ticket where
  | plain
  | oldBound
  | reserveBound
  | cap (i : Index)
  | absent (i : Index)
  | liveCap (i : Index)
  | child (i : Index)
  | bulk (forest : Bool) (shares : Point)
  | keep (wide : Bool) (sel : Index → Bool) (shares : Point)
  | mix (wide refined : Bool) (n : Nat) (i : Index) (q gamma : Rat) (forest : Bool)
  | measured (i : Index) (q : Rat)
  | openAt (table : List Row) (i j : Index) (q : Rat) (forest geometric : Bool)
  | stamp (table : List Row) (i : Index) (q stamp : Rat) (last : Bool)

def Ticket.actions : Ticket → List Action
  | .plain => [.direct]
  | .oldBound | .reserveBound | .cap _ | .absent _ | .liveCap _ => []
  | .child i => [.child i false,.child i true]
  | .bulk f q => [.bulk f q]
  | .keep w s q => [.keep w s q]
  | .mix w v n i q _ f => [.mix w v n i q f]
  | .measured i q => [.measured i q]
  | .openAt t i j q f _ => [.front t i j q f]
  | .stamp t i q _ _ => [.front t i i q false]

def observedCharge (o : List Nat) (i : Index) : Bool → Fee
  | false => feature (.live i)
  | true => feeSum fun j => if o.contains j.val then feature (.live j) else zeroFee

def Ticket.forms (o : List Nat) : Ticket → List Fee
  | .plain => ordinary.map directLine
  | .oldBound => [Deterministic.oldBound]
  | .reserveBound => [heldBound]
  | .cap i => [capLine i]
  | .absent i => [(capLine i).times (-1)]
  | .liveCap i => [capCurrent i]
  | .child i => childForms i
  | .bulk f q => ordinary.map (basicLine (bulkTime q) (bulkLoss f q))
  | .keep w s q => holdForms w s q
  | .mix w v n i q g f => mixForms w v n i q g f
  | .measured i q => ordinary.map (basicLine ((feature (.remain i)).times q) (liveTrial i q))
  | .openAt t i j q f y => t.map (headLine i j q f y)
  | .stamp t i q s last => t.map (stampedLine i q s (observedCharge o i last))

end OnlineRTSP.Deterministic
