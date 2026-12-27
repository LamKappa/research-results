import Candidate.Offline2087.Dual
namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network Payment

variable {V : Type} {vs : List V} {o : V} {p : V → Rat} {z : List (Lot V)} {lam : Rat}
def join (S T : Side V) : Side V := fun v => S v || T v
def meet (S T : Side V) : Side V := fun v => S v && T v
def Saturated (vs : List V) (o : V) (p : V → Rat) (z : List (Lot V))
    (lam : Rat) (S : Side V) :=
  S o=false ∧ debt vs z S=lam*region vs p S

theorem inside_meet (vs : List V) (C S T : Side V) :
    inside vs C (meet S T)=true ↔ inside vs C S=true ∧ inside vs C T=true := by
  simp only [inside_iff,meet,Bool.and_eq_true]
  exact ⟨fun h => ⟨fun v m k => (h v m k).1,fun v m k => (h v m k).2⟩,
    fun h v m k => ⟨h.1 v m k,h.2 v m k⟩⟩

theorem inside_join (vs : List V) (C S T : Side V)
    (t : inside vs C S=true ∨ inside vs C T=true) : inside vs C (join S T)=true := by
  simp only [inside_iff,join,Bool.or_eq_true] at *
  intro v m k
  exact t.elim (fun h => .inl (h v m k)) (fun h => .inr (h v m k))

theorem debt_super (nn : ∀ t ∈ z, 0 ≤ t.amount) (vs : List V) (S T : Side V) :
    debt vs z S+debt vs z T ≤ debt vs z (meet S T)+debt vs z (join S T) := by
  unfold debt;rw [←sumOn_add,←sumOn_add]
  apply sumOn_mono;intro t m
  have a := nn _ m
  have b := inside_meet vs t.side S T
  have c := inside_join vs t.side S T
  grind

theorem region_sum (vs : List V) (p : V → Rat) (S T : Side V) :
    region vs p S + region vs p T = region vs p (meet S T)+region vs p (join S T) := by
  unfold region;rw [←sumOn_add,←sumOn_add]
  apply sumOn_congr;intro v _
  unfold meet join;grind

theorem closure (b : Budget vs o z p lam) {S T : Side V}
    (s : Saturated vs o p z lam S) (t : Saturated vs o p z lam T) :
    Saturated vs o p z lam (meet S T) ∧ Saturated vs o p z lam (join S T) := by
  have ms : meet S T o=false := by rw [meet,s.1];rfl
  have js : join S T o=false := by rw [join,s.1,t.1];rfl
  have e := b.localBound _ ms
  have f := b.localBound _ js
  have k := debt_super b.nn vs S T
  rw [s.2,t.2,←Rat.mul_add,region_sum,Rat.mul_add] at k
  exact ⟨⟨ms,by grind⟩,⟨js,by grind⟩⟩

theorem saturation_union (b : Budget vs o z p lam) (l : List (Side V))
    (s : ∀ C ∈ l, Saturated vs o p z lam C) :
    Saturated vs o p z lam (l.foldr join (fun _ => false)) := by
  induction l with
  | nil =>
    let Z : Side V := fun _ => false
    have h := b.localBound Z rfl
    have e : region vs p Z=0 := by unfold region;exact all_zero _
    have a : 0 ≤ debt vs z Z := by
      apply nn_sum;intro t m;have := b.nn t m;split <;> grind
    rw [e,Rat.mul_zero] at h
    change Saturated vs o p z lam Z
    exact ⟨rfl,by rw [e,Rat.mul_zero];exact Rat.le_antisymm h a⟩
  | cons x xs ih =>
    exact (closure b (s x (.head _)) (ih fun _ m => s _ (.tail _ m))).2

variable [DecidableEq V]

def absent (o : V) (g : Graph V) : Side V := fun v => decide (v ∉ o::vertices g)

theorem absence_union (o : V) (g c : Graph V) :
    absent o (extend g c)=meet (absent o g) (absent o c) := by
  have touch (v : V) : v ∈ vertices (extend g c) ↔ v ∈ vertices g ∨ v ∈ vertices c := by
    simp only [vertex_iff,extend,extra,List.mem_append,List.mem_filter,decide_eq_true_eq]
    constructor
    · rintro ⟨e,m,h⟩;rcases m with t|⟨t,_⟩
      · exact .inl ⟨_,t,h⟩
      · exact .inr ⟨_,t,h⟩
    · rintro (⟨e,m,h⟩|⟨e,m,h⟩)
      · exact ⟨e,.inl m,h⟩
      · exact ⟨e,by by_cases k : e ∈ g <;> grind,h⟩
  funext v
  simp only [absent,meet,List.mem_cons,touch]
  grind

theorem missing_prize (vs : List V) (p : V → Rat) (o : V) (g : Graph V) :
    region vs p (absent o g)+prize vs p o g=sumOn vs p := by
  unfold region prize gain;rw [←sumOn_add]
  apply sumOn_congr;intro v _;unfold absent;grind

end Offline2087.Quota
