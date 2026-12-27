import Candidate.Offline2087.BookStep
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {f : Field C V} {g h b : Routes C V} {S T : Side V} {p q : Post C V}
    {i j : C} {x y : V} {e : C × Edge V} {u : Edge V}
    {K Q : Nat} {A : Rat}
variable {P : Query C V} {B N M : Nat} {L : List (Rent.Payment V)}
    {r : Book C V} {γ : Rat} {l : List (Side V)} {a : Ground V}


def zero (f : Field C V) (K : Nat) (P : Query C V) (S : Side V) :=
  (survey f S K).flatMap fun U =>
    (P U).flatMap fun g => (P (rest S [U])).map fun h => g++h

omit [DecidableEq V] [DecidableEq C] in
theorem zero_ports (p : Post C V) {g : Routes C V} (n : hits g T=[]) :
    doors p g T=p.filter (fun t => T t.2) := by rw [doors,n,List.map_nil,List.append_nil]

omit [DecidableEq V] [DecidableEq C] in
theorem ground_zero (m : e∈g) (n : hits g T=[]) (s : hits g S=[]) :
    rest S [T] e.2.1=rest S [T] e.2.2 := by
  simp only [rest,List.any_cons,List.any_nil,no_exit n m,no_exit s m]

theorem reduced (v : Legal f S p g) (n : hits g T=[])
    (m : ∃ x, S x=true ∧ T x=false) : (doors p g T).length<p.length := by
  obtain ⟨x,a,b⟩ := m
  let R := rest S [T]
  have z : hits g S=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr;intro e m
    obtain ⟨i,c⟩ := hit_iff.mp m
    exact c ((v.roads _ i).1.trans (v.roads _ i).2.symm)
  have r : hits g R=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr;intro e m
    obtain ⟨i,c⟩ := hit_iff.mp m
    exact c (ground_zero i n z)
  have w := inner_legal v (T:=R) (fun y m => (rest_iff.mp m).1)
  have d : R x=true := by simp [R,rest,a,b]
  obtain ⟨t,h,q⟩ := w.presence d
  rw [zero_ports p r] at h
  rw [zero_ports p n]
  have y : T t.2=false := (rest_iff.mp q).2 T (.head _)
  have e : (p.filter fun z => T z.2).length ≤ p.length := List.length_filter_le ..
  have i : (p.filter fun z => T z.2).length ≠ p.length := by
    intro k;have a := List.length_filter_eq_length_iff.mp k t (List.mem_filter.mp h).1
    change T t.2=true at a;grind
  omega

omit [DecidableEq V] in
theorem recovered (a : Charges f γ [] g h) : Attains f g h γ := by
  have n : value f.d g []=0 := by
    apply Eq.trans _ (all_zero g);apply sumOn_congr;intro e _;rfl
  intro i
  have q := a i;rw [n] at q
  unfold spentBefore;grind

theorem bisect (v : Legal f S p g) (k : p.length≤K+1) (len : g.length≤B)
    (ready : Sufficient f γ B K P) (budget : 1≤γ)
    (n : hits g T=[]) (q : WithinSet T S) (x : ∃ u, T u=true)
    (y : ∃ v, S v=true ∧ T v=false) (candidate : T∈survey f S (K+1)) :
    ∃ w ∈ zero f (K+1) P S, Fits f S p g w ∧ Attains f g w γ := by
  let R := rest S [T]
  have sub : WithinSet R S := fun _ m => (rest_iff.mp m).1
  have z : hits g S=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr;intro e m
    obtain ⟨i,c⟩ := hit_iff.mp m
    exact c ((v.roads _ i).1.trans (v.roads _ i).2.symm)
  have r : hits g R=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr;intro e m
    obtain ⟨i,c⟩ := hit_iff.mp m
    exact c (ground_zero i n z)
  have first : (doors p g T).length≤K := by have := reduced v n y;omega
  have second : (doors p g R).length≤K := by
    obtain ⟨w,m⟩ := x
    have a := reduced v r ⟨w,q w m,by simp [R,rest,m]⟩
    omega
  obtain ⟨a,ma,sa,ea⟩ := ready _ _ _ (inner_legal v q) first (Nat.le_trans (inner_size ..) len)
  obtain ⟨b,mb,sb,eb⟩ := ready _ _ _ (inner_legal v sub) second (Nat.le_trans (inner_size ..) len)
  let ps := [(T,a),(R,b)]
  have d : District S (ps.map Prod.fst) := by
    change District S [T,R]
    have w := subdivision (List.pairwise_singleton separate T)
      (T:=S) (fun U m => by rw [List.mem_singleton.mp m];exact q)
    refine ⟨fun x => by rw [w.cover];simp [R];grind,?_⟩
    have f : separate T R := fun v m => by simp [R,rest,m]
    exact List.pairwise_cons.mpr ⟨fun v m => by rw [List.mem_singleton.mp m];exact f,
      List.pairwise_singleton _ _⟩
  have t : exterior g S (ps.map Prod.fst)=[] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro e m
    obtain ⟨u,_,_,p⟩ := exterior_iff.mp m
    simp [ps,outside,Rent.crosses,no_exit n u,no_exit r u] at p
  have c := compose v (T:=S) (fun _ h => h) d (by
    intro u m;rcases List.mem_cons.mp m with rfl|h
    · exact sa
    · rw [List.mem_singleton.mp h];exact sb)
  have payment := Charges.combine (L:=[]) (g:=g) (f:=f) d budget (by
    intro u m;rcases List.mem_cons.mp m with rfl|h
    · exact Charges.full ea (by simp [Rent.value,separatedBy,all_zero])
    · rw [List.mem_singleton.mp h]
      exact Charges.full eb (by simp [Rent.value,separatedBy,all_zero]))
  rw [t,root_edges v.roads,v.root_doors] at c
  rw [t,root_edges v.roads] at payment
  have app : ps.flatMap Prod.snd=a++b := by simp [ps]
  rw [app,List.nil_append] at c payment
  exact ⟨a++b,List.mem_flatMap.mpr ⟨_,candidate,List.mem_flatMap.mpr
    ⟨_,ma,List.mem_map.mpr ⟨_,mb,rfl⟩⟩⟩,c,recovered payment⟩
end Offline2087.Blocks
