import Candidate.Offline2087.Forest

namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Quota Payment
variable {V : Type} {vs : List V} {a : Parts V} {g : Graph V}

theorem volume_pos {S : Side V} (m : ∃ v ∈ vs, S v=true) : 1 ≤ volume vs S := by
  obtain ⟨v,h,k⟩ := m
  have e := member_le (fun v _ => bit_nn (S v)) h
  rw [k] at e;exact e

variable [DecidableEq V]

def single (x : V) : Side V := fun v => decide (v=x)
def singles (vs : List V) := vs.map single

theorem single_volume (d : vs.Nodup) (v : V) (m : v ∈ vs) :
    volume vs (single v)=1 := by
  have e := sum_one d m (fun _ => (1:Rat))
  unfold volume
  rw [sumOn_congr _ (g:=fun x => if v=x then 1 else 0) (fun x _ => by
    unfold Quota.bit single;grind)]
  exact e

theorem single_partition (all : ∀ x, x ∈ vs) (d : vs.Nodup) : Partition (singles vs) := by
  constructor
  · intro C m;obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
    exact ⟨v,decide_eq_true rfl⟩
  · intro v
    have z := one_card (singles vs) v
    rw [singles,sum_map] at z
    have k : sumOn vs (fun c => Quota.bit (single c v))=1 := by
      have u := sum_one d (all v) (fun _ => (1:Rat))
      simp only [single,Quota.bit,decide_eq_true_eq];exact u
    rw [k] at z
    apply Rat.natCast_inj.mp
    rw [Rat.natCast_ofNat];exact z.symm

theorem initial (all : ∀ x, x ∈ vs) (d : vs.Nodup) : Forest vs (singles vs) [] := by
  refine ⟨single_partition all d,List.nodup_nil,?_,?_,?_,?_⟩
  · intro S m
    change (0:Rat)+1 ≤ _
    rw [Rat.zero_add];exact volume_pos m
  · intro C _ e h;contradiction
  · intro C m
    obtain ⟨v,k,rfl⟩ := List.mem_map.mp m
    change volume vs (single v) ≤ 0+1
    rw [single_volume d v k,Rat.zero_add];exact Rat.le_refl
  · intro C m f _ u v x y
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp m
    unfold single at x y;grind

omit [DecidableEq V] in
theorem block_same (ok : Partition a) (done : ∀ e, ¬openEdge a e)
    (x y : V) : ∃ C ∈ a, C x=true ∧ C y=true := by
  obtain ⟨C,m,h⟩ := ok.find x
  have f := done (x,y)
  have n : crosses C (x,y)≠true := fun e => f ⟨C,m,e⟩
  simp only [crosses,h] at n
  exact ⟨C,m,h,by grind⟩

omit [DecidableEq V] in
theorem closed_root (u : Forest vs a g) (done : ∀ e, ¬openEdge a e)
    (o : V) (f : V → Bool) (h : ConstantOn f g) (root : f o=true) :
    ∀ v, f v=true := by
  intro v
  obtain ⟨C,m,t,b⟩ := block_same u.parts done v o
  exact (u.paths C m f h v o t b).trans root

theorem completed (u : Forest vs a g) (done : ∀ e, ¬openEdge a e)
    (o : V) (asleep : List (Side V)) :
    Spanning vs o ⟨g,asleep⟩ := by
  refine ⟨u.nodup,?_,?_,u.sparse⟩
  · intro f h c e _
    have hit := closed_root u done o f c (h o (.head _))
    exact ⟨hit _,hit _⟩
  · let f := fun v => decide (v ∈ o::vertices g)
    have c : ConstantOn f g := by
      intro e m
      have t := endpoints g e m
      have x : f e.1=true := decide_eq_true (.tail _ t.1)
      have y : f e.2=true := decide_eq_true (.tail _ t.2)
      exact x.trans y.symm
    exact fun v => of_decide_eq_true (closed_root u done o f c (decide_eq_true (.head _)) v)

end Offline2087.Growth
