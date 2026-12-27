import Candidate.Offline2087.Transport
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type}

def outside (l : List (Side V)) (e : Edge V) :=
  l.any fun U => Rent.crosses U e
def exterior (g : Routes C V) (T : Side V) (l : List (Side V)) :=
  (inner T g).filter (fun e => outside l e.2)
def patch (p : Post C V) (g : Routes C V) (m : Side V × Routes C V) : Patch C V :=
  ⟨m.1,doors p g m.1,inner m.1 g,m.2⟩

def separate (U W : Side V) := ∀ v, U v=true → W v=false
structure District (T : Side V) (l : List (Side V)) : Prop where
  cover : ∀ x, T x=true ↔ ∃ U∈l, U x=true
  disjoint : l.Pairwise separate

variable {l : List (Side V)} {U W T : Side V} {x y : V}
    {g : Routes C V} {p : Post C V} {e : C × Edge V} {u : Edge V}
theorem separate_flip (q : separate U W) : separate W U := by
  intro v h;have := q v;grind

theorem apart {A : Type} (p : A → Side V) {r : List A}
    (t : r.Pairwise (fun x y => separate (p x) (p y))) {a b : A}
    (m : a ∈ r) (n : b ∈ r) (u : p a x=true) (v : p b x=true) : a=b := by
  induction r with
  | nil => contradiction
  | cons z r ih =>
    obtain ⟨a₀,d⟩ := List.pairwise_cons.mp t
    rcases List.mem_cons.mp m with rfl|ma <;> rcases List.mem_cons.mp n with rfl|na
    · rfl
    · have c := a₀ _ na x u;grind
    · have c := a₀ _ ma x v;grind
    · exact ih d ma na

theorem District.sub (k : District T l) (m : U ∈ l) : WithinSet U T :=
  fun _ q => (k.cover _).mpr ⟨_,m,q⟩

theorem District.alien (k : District T l) (m : U∈l) (v : U x=true) :
    outside l (x,y)=true ↔ U y=false := by
  constructor
  · intro t
    obtain ⟨W,u,b⟩ := List.any_eq_true.mp t
    by_cases z : U y=true
    · have e : W=U := by
        unfold Rent.crosses at b
        dsimp only at b
        by_cases a : W x=true
        · exact apart (fun v : Side V => v) k.disjoint u m a v
        · exact apart (fun v : Side V => v) k.disjoint u m (x:=y) (by change W y=true;grind) z
      subst W;simp [Rent.crosses,v,z] at b
    · exact Bool.eq_false_iff.mpr z
  · intro b
    exact List.any_eq_true.mpr ⟨U,m,by simp [Rent.crosses,b,v]⟩

theorem swap (l : List (Side V)) (x y : V) : outside l (x,y)=outside l (y,x) := by
  have k : (fun U : Side V => Rent.crosses U (x,y))=(fun U => Rent.crosses U (y,x)) :=
    funext (fun _ => Bool.xor_comm _ _)
  rw [outside,outside,k]

theorem exterior_iff :
    e ∈ exterior g T l ↔ e∈g ∧ T e.2.1=true ∧ T e.2.2=true ∧ outside l e.2=true := by
  simp only [exterior,List.mem_filter,inner_iff,and_assoc]

variable [DecidableEq C] {i : C}
theorem outer_iff :
    u ∈ paint (exterior g T l) i ↔ u∈paint g i ∧ T u.1=true ∧ T u.2=true ∧ outside l u=true := by
  rw [painted,exterior_iff,painted]

theorem District.seam (k : District T l) (m : U∈l) :
    x ∈ pins (doors p g U) i ↔
      U x=true ∧ x∈offered (pins (doors p g T)) (paint (exterior g T l)) i := by
  rw [door_iff,offered,List.mem_append,door_iff,vertex_iff]
  constructor
  · rintro ⟨v,h|⟨⟨a,b⟩,q,r⟩⟩
    · exact ⟨v,.inl ⟨k.sub m x v,.inl h⟩⟩
    refine ⟨v,?_⟩
    have t := k.sub m x v
    change a=x ∧ _ ∨ b=x ∧ _ at r
    rcases r with ⟨rfl,z⟩|⟨rfl,z⟩
    · cases d : T b with
      | false => exact .inl ⟨t,.inr ⟨_,q,.inl ⟨rfl,d⟩⟩⟩
      | true => exact .inr ⟨_,outer_iff.mpr ⟨q,t,d,(k.alien m v).mpr z⟩,.inl rfl⟩
    · cases d : T a with
      | false => exact .inl ⟨t,.inr ⟨_,q,.inr ⟨rfl,d⟩⟩⟩
      | true =>
        have u : outside l (a,b)=true := by rw [swap];exact (k.alien m v).mpr z
        exact .inr ⟨_,outer_iff.mpr ⟨q,d,t,u⟩,.inr rfl⟩
  · rintro ⟨v,a|⟨⟨a,b⟩,q,r⟩⟩
    · refine ⟨v,?_⟩
      rcases a.2 with h|⟨e,t,s⟩
      · exact .inl h
      have left := k.sub m e.1
      have right := k.sub m e.2
      exact .inr ⟨e,t,by grind⟩
    · obtain ⟨h,_,_,e⟩ := outer_iff.mp q
      change a=x ∨ b=x at r
      refine ⟨v,.inr ⟨(a,b),h,?_⟩⟩
      rcases r with rfl|rfl
      · exact .inl ⟨rfl,(k.alien m v).mp e⟩
      · rw [swap] at e
        exact .inr ⟨rfl,(k.alien m v).mp e⟩
end Offline2087.Blocks
