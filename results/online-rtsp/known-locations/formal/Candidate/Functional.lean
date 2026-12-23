import Candidate.LooseBudget

namespace OnlineRTSP.Deterministic

/-- Coordinates used by the electronic records, in their original order.
    The zeroth coordinate is 1 on points and 0 on directions. -/
structure Record16 where
  origin : Rat
  x : Rat
  R : Rat
  F : Rat
  V : Rat
  sigma : Rat
  y : Rat
  remain : Point
  reserve : Rat
  masses : Point

def products (a v : Record16) :=
  a.origin*v.origin + a.x*v.x+a.R*v.R+a.F*v.F+a.V*v.V+
  a.sigma*v.sigma+a.y*v.y+dot a.remain v.remain+a.reserve*v.reserve+dot a.masses v.masses

def atStatus (B : Rat) (s : Status) : Record16 :=
  ⟨1,s.x,3/2-(s.levels 0+s.levels 1),B+s.levels 2-s.levels 1,
    1+alpha*(1+s.x+s.levels 3)+s.levels 2,s.sigma,s.y,
    fun i => 3/2*s.masses i - s.debits i,s.levels 2,s.masses⟩

def toForm (B : Rat) (a : Record16) : Form :=
  ⟨a.origin+3/2*a.R+B*a.F+(1+alpha)*a.V, a.x+alpha*a.V, a.y, a.sigma,
    quad (-a.R) (-a.R-a.F) (a.F+a.V+a.reserve) (alpha*a.V),
    fun j => -a.remain j,fun j => a.masses j+3/2*a.remain j⟩

theorem normalizes (B : Rat) (a : Record16) (s : Status) :
    (toForm B a).value s = products a (atStatus B s) := by
  simp only [Form.value,products,atStatus,toForm,dot,qa,qb,qc,qd]
  grind

theorem record_exact {Route : Type} (p : Launch) (z : Proposal Route) (d : Rat) :
    atStatus p.B (current p z d) =
    ⟨1,p.x,p.work,free p z d,limit p z d,spare p z,p.y,p.remain,buffer p z d,p.masses⟩ := by
  have len : 3/2-(p.L-p.excess+p.excess)=p.work := by unfold Launch.L;grind
  have inv : (fun i => 3/2*p.masses i-p.dec i) = p.remain := by
    funext i;unfold Launch.dec;grind
  simp only [atStatus,current,control,qa,qb,qc,qd,len,inv]
  rfl

def zeroP : Point := fun _ => 0
def rowRent : Record16 := ⟨0,0,0,1,1,0,0,zeroP,1,zeroP⟩
def rowDelay : Record16 := ⟨0,0,0,0,alpha,0,0,zeroP,0,zeroP⟩
def rowSlack : Record16 := ⟨0,0,0,0,0,1,0,zeroP,0,zeroP⟩
def rowA (i : Index) : Record16 := ⟨0,0,-1,-1,0,0,0,unitAt i (-1),0,zeroP⟩
def rowL (i : Index) : Record16 := ⟨0,0,-1,0,0,0,0,unitAt i (-1),0,zeroP⟩

def ray (g : Area) (v : Record16) :=
  v=rowRent ∨ v=rowDelay ∨ (v=rowSlack ∧ g.slack ≠ .early) ∨
    ∃ j, v=rowL j ∨ (v=rowA j ∧ g.avail ≠ .early)

theorem ray_exact (g : Area) (B Z : Rat) (a : Record16) :
    (toForm B a).directions g Z ↔ ∀ v, ray g v → products a v ≤ Z := by
  have z : ∀ t, dot t zeroP = 0 := by intro t;unfold dot zeroP;grind
  have r : products a rowRent = (toForm B a).axis 2 := by
    simp only [products,rowRent,toForm,qc,z];grind
  have d : products a rowDelay = (toForm B a).axis 3 := by
    simp only [products,rowDelay,toForm,qd,z];grind
  have s : products a rowSlack = (toForm B a).clock := by
    simp only [products,rowSlack,toForm,z];grind
  have l (j) : products a (rowL j) = (toForm B a).axis 0+(toForm B a).debit j := by
    simp only [products,rowL,toForm,qa,z,dot_unit];grind
  have t (j) : products a (rowA j) = (toForm B a).axis 1+(toForm B a).debit j := by
    simp only [products,rowA,toForm,qb,z,dot_unit];grind
  constructor
  · rintro ⟨rr,dd,ss,ww⟩ v (rfl|rfl|⟨rfl,sd⟩|⟨j,rfl|⟨rfl,ad⟩⟩)
    · rwa [r]
    · rwa [d]
    · rw [s];exact ss sd
    · rw [l];exact (ww j).1
    · rw [t];exact (ww j).2 ad
  · intro h
    refine ⟨?_,?_,?_,?_⟩
    · rw [←r];exact h _ (.inl rfl)
    · rw [←d];exact h _ (.inr (.inl rfl))
    · intro n;rw [←s];exact h _ (.inr (.inr (.inl ⟨rfl,n⟩)))
    · intro j;constructor
      · rw [←l];exact h _ (.inr (.inr (.inr ⟨j,.inl rfl⟩)))
      · intro n;rw [←t];exact h _ (.inr (.inr (.inr ⟨j,.inr ⟨rfl,n⟩⟩)))

end OnlineRTSP.Deterministic
