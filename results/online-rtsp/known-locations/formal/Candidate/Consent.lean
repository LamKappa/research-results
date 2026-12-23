import Candidate.ReferenceTravel
namespace OnlineRTSP.Deterministic
variable {V : Type} {r : Request} {o : List Nat} {x : Nat} {i j : Index}
  {k n d : Nat} {t : Ticket} {a : Action} {v : Rat} {w : Bool}

def LegalRate (q : Rat) : Prop := ∃ k : Nat, k≤40 ∧ q=Route.fraction k

def NextHead (o : List Nat) (i j : Index) :=
  i=j ∨ (j.val∈o ∧ o.idxOf i.val<o.idxOf j.val)

def SetAside (r : Request) (sel : Index→Bool) (q : Point) :=
  (∃ j, sel j=true) ∧ ∀ j,sel j=true → j.val<r.heads ∧ q j=0

def Lawful (r : Request) (o : List Nat) : Action → Prop
  | .direct => True
  | .child i _ => r.child=some i.val
  | .bulk _ q => ∀ j,LegalRate (q j)
  | .keep _ sel q => (∀ j,LegalRate (q j)) ∧ SetAside r sel q
  | .mix _ _ n i q _ => 2≤n ∧ n≤r.heads ∧ i.val<n ∧ LegalRate q ∧ 0<q ∧ q≤1/2
  | .measured i q => i.val∈o ∧ LegalRate q ∧ 0<q
  | .front l i j q _ =>
    i.val∈o ∧ NextHead o i j ∧ LegalRate q ∧ 0<q ∧ Covers l true ∧ l∈priceTables

theorem LegalRate.zero : LegalRate 0 := ⟨0,by decide,by decide +kernel⟩
theorem LegalRate.one : LegalRate 1 := ⟨40,by decide,by decide +kernel⟩
theorem LegalRate.bounds (e : LegalRate v) : 0≤v ∧ v≤1 := by
  obtain ⟨k,p,rfl⟩ := e
  have a := Rat.natCast_le_natCast.mpr p;rw [Rat.natCast_ofNat] at a
  have := Rat.natCast_nonneg (a:=k)
  unfold Route.fraction;grind

theorem LegalRate.intermediate (e : LegalRate v) (pos : 0<v) (below : v<1) :
    ∃ k∈Route.shares,v=Route.fraction k := by
  obtain ⟨k,p,rfl⟩ := e
  refine ⟨k,(Route.shares_spec _).mpr ?_,rfl⟩
  have a : k≠0 := by intro e;subst k;exact (by decide +kernel : ¬0<Route.fraction 0) pos
  have b : k≠40 := by intro e;subst k;exact (by decide +kernel : ¬Route.fraction 40<1) below
  omega

theorem shares_code (u : f0 x≤40) (v : f1 x≤40) (a : f2 x≤40) (b : f3 x≤40) :
    ∀ j,LegalRate (codeShares x j) := by
  intro j
  rcases choices j with rfl|rfl|rfl|rfl
  · exact ⟨_,u,rfl⟩
  · exact ⟨_,v,rfl⟩
  · exact ⟨_,a,rfl⟩
  · exact ⟨_,b,rfl⟩

def bitset (m n : Nat) := (m >>> n)%2
def checkMask (n m : Nat) :=
  let keys := (List.range 4).filter (fun a => bitset m a==1)
  !keys.isEmpty && keys.all (fun a => decide (a<n))

theorem masks_all :
    (List.range 4).all (fun n => (List.range (2^n)).all (fun m => (m==0)||checkMask n m))=true :=
  by decide +kernel

end OnlineRTSP.Deterministic

