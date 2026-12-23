import Candidate.TwoCircuits
namespace OnlineRTSP.Excursion
open Network
variable {V : Type} [DecidableEq V] {pool vs marks need later kept rest : List V}
    {d : Space V} {o x y : V} {g h k : Graph V} {a b : Trip V}

variable {fixed nodes : List V}


def repair (d : Space V) (pool vs : List V) (o : V) (fixed : List V) (g : Graph V) :=
  let connector := spanning fixed o (fare d)
  (g++minimumPairs pool vs o d g)++(connector++connector)

theorem parity_repair {b : Graph V} (h : Pairing g k) : even ((g++k)++(b++b)) := by
  intro x
  rw [odd_join,odd_join,odd_join,pairing_parity h];simp

omit [DecidableEq V] in
theorem add_routes (late : Covers later fixed g) (all : Covers need (marks++fixed) g)
    (tree : Covers fixed [o] h) (k : Graph V) :
    Covers later [o] ((g++k)++(h++h)) ∧ Covers need (o::marks) ((g++k)++(h++h)) := by
  constructor
  · intro c start flat
    obtain ⟨s,t⟩ := (constant_join ..).mp flat
    exact late c (tree c start ((constant_join ..).mp t).1) ((constant_join ..).mp s).1
  · intro c start flat
    obtain ⟨s,t⟩ := (constant_join ..).mp flat
    have fixed0 := tree c (by simpa using (start o (.head _))) ((constant_join ..).mp t).1
    apply all c _ ((constant_join ..).mp s).1
    intro i m;rcases List.mem_append.mp m with a|b
    · exact start _ (.tail o a)
    · exact fixed0 _ b

theorem repair_correct (d : Space V) (full : ∀ x, x ∈ pool) (unique : pool.Nodup)
    (nd : vs.Nodup) (clean : fixed.Nodup) (p : o ∈ fixed) (sub : fixed ⊆ vs)
    (loc : Local vs g) (late : Covers later fixed g) (all : Covers need (marks++fixed) g) :
    let H := repair d pool vs o fixed g
    Local vs H ∧ even H ∧ Covers later [o] H ∧ Covers need (o::marks) H ∧
      sumOn H (fare d) ≤ sumOn g (fare d)+Price.mu pool vs d/2+2*Geo.treeCost d fixed o := by
  have price := Price.prices_for_repair full unique nd (sub p) d loc
  rw [Stored.pairs_eq pool full] at price
  have ⟨a,b,_⟩ := spanning_valid clean p (fare d)
  have incl : Local vs (spanning fixed o (fare d)) :=
    fun e m => ⟨sub (a e m).1,sub (a e m).2⟩
  have cov := add_routes late all b (minimumPairs pool vs o d g)
  refine ⟨local_union (local_union loc (pair_local price.1 loc)) (local_union incl incl),
    parity_repair price.1,cov.1,cov.2,?_⟩
  dsimp only [repair]
  rw [sum_append,sum_append,sum_append,Geo.treeCost]
  have := price.2;grind

def repaired (d : Space V) (pool vs : List V) (o : V) (fixed marks : List V) (g : Graph V) :=
  loops (repair d pool vs o fixed g) o marks

theorem repaired_price (d : Space V) (full : ∀ x, x ∈ pool) (unique : pool.Nodup)
    (nd : vs.Nodup) (clean : fixed.Nodup) (p : o ∈ fixed) (sub : fixed ⊆ vs)
    (road : marks ⊆ vs) (loc : Local vs g) (late : Covers later fixed g)
    (all : Covers need (marks++fixed) g) :
    let v := repaired d pool vs o fixed marks g
    Rides vs need later o v ∧ marks ⊆ o::v.1 ∧ total d o v ≤ via d o o marks+
      (sumOn g (fare d)+Price.mu pool vs d/2+2*Geo.treeCost d fixed o) := by
  obtain ⟨local0,eq,r,a,c⟩ := repair_correct d full unique nd clean p sub loc late all
  obtain ⟨i,j,z⟩ := double_ride d (sub p) road local0 eq r a
  exact ⟨i,j,Rat.le_trans z (Rat.add_le_add_left.mpr c)⟩

end OnlineRTSP.Excursion
