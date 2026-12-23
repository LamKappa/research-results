import Candidate.ServiceDuties
namespace OnlineRTSP.Excursion
open Network
variable {V : Type} [DecidableEq V] {pool vs marks need later kept rest : List V}
    {d : Space V} {o x y : V} {g h k : Graph V} {a b : Trip V}

variable {fixed nodes : List V}

variable {roads : List V × List V} {pending : V → Bool} {B E : Rat}


def outlay (d : Space V) (o : V) (B : Rat) (p : List V × List V) :=
  max 0 (via d o o p.1-B)+via d o o p.2

theorem reserve_only (eq : even g) (d : Space V) (o : V) (marks : List V) :
    via d o o (loops g o marks).2 ≤ sumOn g (fare d) := by
  let a := trace g.length o g
  have q : Recorded o o g a := runs_trace (even_loop _ eq) (Nat.le_refl _)
  have k := exact_length q d
  have nn : 0 ≤ sumOn a.left (fare d) := nn_sum (fun _ _ => d.pos ..)
  change via d o o a.way ≤ _
  grind

theorem padded_cost (d : Space V) (need : List V) (pending : V → Bool)
    (cover : via d o o marks ≤ B+E) (nn : 0 ≤ E) (eq : even g)
    (h : total d o (loops g o marks) ≤ via d o o marks+sumOn g (fare d)) :
    outlay d o B (cleanUp need pending (loops g o marks)) ≤ sumOn g (fare d)+E := by
  have a := Rat.le_trans (clean_cost d need pending _ o) h
  have z : via d o o (cleanUp need pending (loops g o marks)).2 ≤
      via d o o (loops g o marks).2 := via_subsequence d _ _ (Bit.keptList _ _)
  have b := reserve_only eq d o marks
  unfold total at a;unfold outlay;grind

structure Prepared (vs need fixed marks : List V) (o : V) : Prop where
  distinct : vs.Nodup
  required : need.Nodup
  unique : fixed.Nodup
  root : o ∈ fixed
  outside : o ∉ need
  contacts : fixed ⊆ vs
  has : need ⊆ vs
  chosen : marks ⊆ need

def validMove (need marks : List V) (pending : V → Bool) (p : List V × List V) :=
  Duties need pending p ∧ ∀ x ∈ marks, pending x=false → x ∈ p.1

def insert (d : Space V) (pool vs need fixed marks : List V) (o : V)
    (pending : V → Bool) (g : Graph V) :=
  cleanUp need pending (repaired d pool vs o fixed marks g)

theorem charge_one (d : Space V) (full : ∀ x, x ∈ pool) (unique : pool.Nodup)
    (p : Prepared vs need fixed marks o) (loc : Local vs g)
    (late : Covers (need.filter pending) fixed g) (all : Covers need (marks++fixed) g)
    (cover : via d o o marks ≤ B+E) (nn : 0 ≤ E) :
    let r := insert d pool vs need fixed marks o pending g
    validMove need marks pending r ∧ outlay d o B r ≤
      sumOn g (fare d)+Price.mu pool vs d/2+2*Geo.treeCost d fixed o+E := by
  obtain ⟨local0,eq,c,t,l⟩ := repair_correct d full unique p.distinct p.unique p.root
    p.contacts loc late all
  have road := List.Subset.trans p.chosen p.has
  obtain ⟨ride,passed,h⟩ := double_ride d (p.contacts p.root) road local0 eq c t
  obtain ⟨perm,s⟩ := clean_partition p.required p.outside ride
  refine ⟨⟨perm,?_⟩,Rat.le_trans (padded_cost d need pending cover nn eq h)
    (Rat.add_le_add_right.mpr l)⟩
  intro x m k
  exact s x (p.chosen m) k ((List.mem_cons.mp (passed m)).resolve_left
    (fun e => p.outside (e ▸ p.chosen m)))

end OnlineRTSP.Excursion
