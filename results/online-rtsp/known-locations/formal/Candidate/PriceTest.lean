import Candidate.TrialPrices
import Candidate.Scaling
import Candidate.TwoPaths
namespace OnlineRTSP.Deterministic

/-- A proposed entrance with its measured losses and working bases.
    If several groups could be first, test one record per possible
    lower bound on first work. All must pass. -/
structure Test where
  table : List Row
  loss : Rat
  useTime : Rat
  N : Rat
  heads : List Rat
  entry : Entry

def endQuote (z : Record16) (u : Test) (s : Rat) (a : Row) :=
  z.R-z.F+u.loss+a.cost u.N (z.F-u.useTime+addTime u.entry) s

def permit (z : Record16) : Entry → Rat
  | .front t => z.V+t
  | .back => z.V+z.sigma

def passes (z : Record16) (u : Test) :=
  u.heads.all fun s => u.table.all fun a => decide (endQuote z u s a ≤ permit z u.entry)

theorem pass_iff {z : Record16} {u : Test} :
    passes z u = true ↔ ∀ s ∈ u.heads, ∀ a ∈ u.table,
      endQuote z u s a ≤ permit z u.entry := by
  simp only [passes,List.all_eq_true,decide_eq_true_eq]

theorem missed {z : Record16} {u : Test} (h : passes z u ≠ true) :
    ∃ s ∈ u.heads, ∃ a ∈ u.table, permit z u.entry < endQuote z u s a := by
  apply Classical.byContradiction
  intro n
  apply h
  rw [pass_iff]
  intro s v a m
  by_cases k : endQuote z u s a ≤ permit z u.entry
  · exact k
  · exact False.elim (n ⟨s,v,a,m,by grind⟩)

theorem pass_ledger {z : Record16} {u : Test} (h : passes z u = true)
    {head : Bool} (c : Covers u.table head) (m : u.table ∈ priceTables)
    {s : Rat} (sh : s ∈ u.heads) (lo : 0 ≤ s) (hi : s ≤ u.N) :
    z.R-z.F+u.loss+ledger head u.N (z.F-u.useTime+addTime u.entry) s ≤ permit z u.entry := by
  obtain ⟨a,v,b⟩ := ledger_covered c m lo hi (z.F-u.useTime+addTime u.entry)
  have p := pass_iff.mp h s sh a v
  unfold endQuote at p
  grind

def plainTest (z : Record16) : Test := ⟨ordinary,0,0,z.R,[0],.back⟩
def regularTest (z : Record16) (w h : Rat) : Test :=
  ⟨ordinary,h,w,z.R-w+h,[0],.back⟩

def FailLine (z : Record16) (p : Cash) (xs : List Fee) :=
  ∃ f ∈ xs, 0 ≤ f.value z p

theorem rejected_line {z : Record16} (p : Cash) (h : passes z (plainTest z) ≠ true) :
    FailLine z p (ordinary.map directLine) := by
  obtain ⟨s,hs,a,m,u⟩ := missed h
  have eq : s=0 := List.mem_singleton.mp hs
  subst s
  refine ⟨_,List.mem_map.mpr ⟨a,m,rfl⟩,?_⟩
  rw [direct_equiv]
  simp only [plainTest,endQuote,permit,addTime,Row.cost] at u
  unfold Row.cost
  grind

theorem reject_record {Route : Type} (p : Launch) (z : Proposal Route) (d : Rat)
    (h : passes (atStatus p.B (current p z d)) (plainTest (atStatus p.B (current p z d))) ≠ true) :
    Rejected p z d := by
  rw [record_exact] at h
  obtain ⟨s,hs,a,m,u⟩ := missed h
  have eq : s=0 := List.mem_singleton.mp hs
  subst s
  refine ⟨a,ordinary_good m,?_⟩
  simp only [plainTest,endQuote,permit,addTime,Row.cost] at u
  unfold Row.cost;grind

theorem miss_regular {z : Record16} {w h : Rat} (test : passes z (regularTest z w h) ≠ true) :
    ∃ a ∈ ordinary, 0 < standard z w a+h := by
  obtain ⟨s,hs,a,m,u⟩ := missed test
  have eq : s=0 := List.mem_singleton.mp hs
  subst s
  refine ⟨a,m,(base_identity (ordinary_good m) ..).mp ?_⟩
  simp only [regularTest,endQuote,permit,addTime,Row.cost] at u
  unfold Row.cost;grind

theorem missed_line {z : Record16} {p : Cash} {w h : Fee}
    (test : passes z (regularTest z (w.value z p) (h.value z p)) ≠ true) :
    FailLine z p (ordinary.map (basicLine w h)) := by
  obtain ⟨a,m,k⟩ := miss_regular test
  refine ⟨_,List.mem_map.mpr ⟨a,m,rfl⟩,?_⟩
  rw [basicLine,fee_plus,normalized_value]
  exact Rat.le_of_lt k

def childPair (i : Index) (a b : Row) :=
  let e := (feature (.mass 3)).times (3/2)
  ((normalized a e).plus (normalized b ((feature (.remain i)).minus e))).plus
    ((feature (.old i)).times (3/2))

def childForms (i : Index) := ordinary.flatMap fun a => ordinary.map (childPair i a)

theorem miss_child {z : Record16} {p : Cash} {i : Index} {x y m n : Rat}
    (l : x ≤ 3/2*z.masses 3) (r : y ≤ 3/2*z.masses 3)
    (len : x+y=z.remain i) (budget : m+n=3/2*p.old i)
    (first : passes z (regularTest z x m) ≠ true)
    (second : passes z (regularTest z y n) ≠ true) : FailLine z p (childForms i) := by
  obtain ⟨a,sa,af⟩ := miss_regular first
  obtain ⟨b,sb,bf⟩ := miss_regular second
  rcases child_pressure a b z.R z.F z.V z.sigma l r af bf with v|v
  · refine ⟨_,List.mem_flatMap.mpr ⟨a,sa,List.mem_map.mpr ⟨b,sb,rfl⟩⟩,?_⟩
    rw [len,budget] at v
    simp only [childPair,fee_plus,fee_times,normalized_value,fee_minus,fee_feature,valAt,standard]
    exact Rat.le_of_lt v
  · refine ⟨_,List.mem_flatMap.mpr ⟨b,sb,List.mem_map.mpr ⟨a,sa,rfl⟩⟩,?_⟩
    rw [len,budget] at v
    simp only [childPair,fee_plus,fee_times,normalized_value,fee_minus,fee_feature,valAt,standard]
    exact Rat.le_of_lt v

end OnlineRTSP.Deterministic
