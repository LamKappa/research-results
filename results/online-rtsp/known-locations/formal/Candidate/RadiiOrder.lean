import Candidate.BetterPlan
namespace OnlineRTSP.Route
open Network
variable {V : Type} {d : Network.Space V} {X Y Z : List V}
    {u v w a b : Series V} {e : List (Arc V)} {c : V → Bool} {k q : Nat}


abbrev Band (V : Type) := V × Rat

def side (r : V → Rat) (b v : V) := decide (r v ≤ r b)
def paid (r : V → Rat) (e : Arc V) (h : Band V) :=
  if crosses (side r h.1) e then h.2 else 0

def traveled (r : V → Rat) (e : Arc V) (t : Rat) :=
  min t (max (r e.2.1) (r e.2.2)) - min t (min (r e.2.1) (r e.2.2))

structure Levels (r : V → Rat) (X : List V) (R : Rat) (l : List (Band V)) : Prop where
  sites : ∀ h ∈ l, h.1 ∈ X ∧ r h.1<R ∧ 0<h.2
  sorted : l.Pairwise (fun x y => r y.1<r x.1)
  total : sumOn l Prod.snd=R
  bound : ∀ a : Arc V, Within X a.2 → sumOn l (paid r a) ≤ traveled r a R

theorem traveled_bound (d : Space V) (x : V) (a : Arc V) (t : Rat) :
    traveled (d.d x) a t ≤ distance d a := by
  have := d.tri x a.2.1 a.2.2
  have := d.tri x a.2.2 a.2.1
  have := d.symm a.2.1 a.2.2
  simp only [traveled,distance,fare];grind

theorem traveled_mono (r : V → Rat) (a : Arc V) {x y : Rat} (le : x ≤ y) :
    traveled r a x ≤ traveled r a y := by
  unfold traveled;grind

theorem pays (r : V → Rat) (X : List V) (v : V) (R : Rat) (p : r v<R)
    (prev : ∀ t ∈ X, r t<R → r t ≤ r v)
    (a : Arc V) (m : Within X a.2) :
    paid r a (v,R-r v) + traveled r a (r v) ≤ traveled r a R := by
  have x := prev _ m.1;have y := prev _ m.2
  rw [paid];split
  · rename_i z
    simp only [crosses,side,bne_iff_ne] at z
    change decide (r a.2.1 ≤ r v) ≠ decide (r a.2.2 ≤ r v) at z
    by_cases l : r a.2.1 ≤ r v
    · have u : R ≤ r a.2.2 := by
        by_cases a0 : r a.2.2<R
        · rw [decide_eq_true l,decide_eq_true (y a0)] at z;contradiction
        · grind
      unfold traveled;dsimp only;grind
    · have u : R ≤ r a.2.1 := by grind
      have t : r a.2.2 ≤ r v := by
        by_cases k : r a.2.2 ≤ r v
        · exact k
        · rw [decide_eq_false l,decide_eq_false k] at z;contradiction
      unfold traveled;dsimp only;grind
  · rw [Rat.zero_add];exact traveled_mono r a (Rat.le_of_lt p)

theorem earlier (r : V → Rat) (X : List V) (R : Rat) (x : V)
    (m : x ∈ X) (p : r x<R) :
    ∃ v ∈ X, r v<R ∧ ∀ t ∈ X, r t<R → r t ≤ r v := by
  let l := X.filter (fun t => decide (r t<R))
  let b := cheapest (fun t => -r t) x l
  have hit : b ∈ l := by
    rcases List.mem_cons.mp (cheapest_mem (fun t => -r t) x l) with z|z
    · unfold b;rw [z];exact List.mem_filter.mpr ⟨m,decide_eq_true p⟩
    · exact z
  have q := List.mem_filter.mp hit
  refine ⟨b,q.1,of_decide_eq_true q.2,?_⟩
  intro t k u
  have low : -r b ≤ -r t := cheapest_le (fun v => -r v) x l
    (.tail _ (List.mem_filter.mpr ⟨k,decide_eq_true u⟩))
  grind

theorem order_levels (r : V → Rat) (X : List V) (x : V)
    (member : x ∈ X) (zero : r x=0) (nn : ∀ v, 0 ≤ r v) {R : Rat} (lo : 0 ≤ R) :
    ∃ l, Levels r X R l := by
  let below := fun T => X.filter (fun x => decide (r x<T))
  suffices run : ∀ n T, 0 ≤ T → (below T).length ≤ n → ∃ l, Levels r X T l from
    run _ R lo (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro T e small
    have same : T=0 := by
      by_cases z : r x<T
      · have a : x ∈ below T := List.mem_filter.mpr ⟨member,decide_eq_true z⟩
        have := List.length_pos_of_mem a;omega
      · grind
    subst T
    refine ⟨[],by simp, .nil,rfl,?_⟩
    intro a _
    change 0 ≤ traveled r a 0;unfold traveled;grind
  | succ n ih =>
    intro T z small
    by_cases positive : 0<T
    · obtain ⟨v,m,p,q⟩ := earlier r X T x member (by grind)
      have bound : (below (r v)).length < (below T).length := by
        refine Join.strict_progress _ _ ?_ m (decide_eq_true p) (decide_eq_false (by grind))
        intro a _ e
        have := of_decide_eq_true e
        exact decide_eq_true (by grind)
      obtain ⟨l,h⟩ := ih (r v) (nn v) (by omega)
      refine ⟨(v,T-r v)::l,?_,List.pairwise_cons.mpr ⟨fun i t => (h.sites i t).2.1,h.sorted⟩,?_,?_⟩
      · intro i t
        rcases List.mem_cons.mp t with rfl|j
        · exact ⟨m,p,by dsimp only;grind⟩
        · obtain ⟨a,b,c⟩ := h.sites _ j
          exact ⟨a,by grind,c⟩
      · change T-r v+sumOn l Prod.snd=T
        rw [h.total];grind
      · intro a u
        change paid r a (v,T-r v)+sumOn l (paid r a) ≤ _
        exact Rat.le_trans ((Rat.add_le_add_left).mpr (h.bound _ u)) (pays _ _ _ _ p q _ u)
    · have eq : T=0 := by grind
      subst T
      refine ⟨[],by simp,.nil,rfl,?_⟩
      intro a _
      change 0 ≤ traveled r a 0;unfold traveled;grind

theorem Levels.bounded {r : V → Rat} {X : List V} {R : Rat} {l : List (Band V)}
    (h : Levels r X R l) : l.length ≤ X.length := by
  have nd : (l.map Prod.fst).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact h.sorted.imp (fun z eq => by rw [eq] at z;grind)
  rw [←List.length_map (f:=Prod.fst)]
  apply List.Nodup.length_le_of_subset nd
  intro a m;obtain ⟨p,u,rfl⟩ := List.mem_map.mp m;exact (h.sites _ u).1
end OnlineRTSP.Route
