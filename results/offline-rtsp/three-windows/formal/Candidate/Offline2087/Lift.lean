import Candidate.Offline2087.Graft
import Candidate.Offline2087.Accounting

/-! Equation (A): expand one shortcut across every selected row.
Pinned history is stored in the first member of each row. -/
namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network Quota Distribution
variable {V A : Type} [DecidableEq V]

abbrev Entry (A V : Type) := A × Graph V
abbrev Rows (A V : Type) := Distribution.Table (Entry A V)
abbrev Roots (A V : Type) := A → Side V

def hits (B : Roots A V) (v : V) (r : Entry A V) := reached (B r.1) r.2 v
def has (e : Edge V) (r : Entry A V) := decide (e ∈ r.2)
def covered (B : Roots A V) (l : Rows A V) (v : V) := Distribution.mass l (hits B v)
def used (l : Rows A V) (e : Edge V) := Distribution.mass l (has e)
def old (l : Rows A V) := Distribution.map Prod.fst l

structure RowsOK (B : Roots A V) (z : Cap V) (l : Rows A V) : Prop where
  norm : normalized l
  rooted : ∀ t ∈ l, Branch (B t.1.1) t.1.2
  cost : ∀ e, used l e ≤ z e
structure Extends (B : Roots A V) (l m : Rows A V) : Prop where
  prior : ∀ p, Distribution.mass (old m) p=Distribution.mass (old l) p
  coverage : ∀ v, covered B l v ≤ covered B m v
  lineage : ∀ w ∈ m, ∃ r ∈ l, w.1.1=r.1.1

variable {B : Roots A V} {l m L : Rows A V} {z : Cap V} {e : Edge V} {p : V}
    {vs : List V} {o : V} {r : V → Rat} {q : Rat}

theorem Extends.refl (B : Roots A V) (l : Rows A V) : Extends B l l :=
  ⟨fun _ => rfl,fun _ => Rat.le_refl,fun t m => ⟨t,m,rfl⟩⟩

theorem Extends.trans (a : Extends B l m) (b : Extends B m L) : Extends B l L := by
  refine ⟨fun p => (b.prior p).trans (a.prior p),
    fun v => Rat.le_trans (a.coverage v) (b.coverage v),?_⟩
  intro w k
  obtain ⟨x,n,d⟩ := b.lineage _ k
  obtain ⟨y,q,t⟩ := a.lineage _ n
  exact ⟨_,q,d.trans t⟩

theorem fill_extends (n : positive l) (u : 0≤q)
    (pick : Entry A V → Bool) (f : Entry A V → Entry A V)
    (same : ∀ w, (f w).1=w.1)
    (rise : ∀ w ∈ l, pick w.1=true → ∀ v, hits B v w.1=true → hits B v (f w.1)=true) :
    Extends B l (fill pick f q l) := by
  constructor
  · intro a;rw [old,old,map_mass,map_mass]
    exact Distribution.equal _ _ n u _ (fun _ _ _ => by rw [same])
  · intro v;exact kept _ _ n u _ (fun a k h => rise a k h v)
  · intro w q
    obtain ⟨x,a,b⟩ := rows pick f _ l w q
    refine ⟨x,a,?_⟩
    rcases b with d|⟨_,d⟩
    · rw [d]
    · rw [d,same]

def reroute (p : V) (e : Edge V) (g : Graph V) :=
  (e.1,p)::(p,e.2)::g.filter (fun u => decide (u≠e))
def replace (B : Roots A V) (p : V) (e : Edge V) (w : Entry A V) : Entry A V :=
  (w.1,graft (B w.1) (reroute p e w.2))

def lift (B : Roots A V) (p : V) (t : Edge V × Rat) (l : Rows A V) :=
  fill (has t.1) (replace B p t.1) t.2 l

theorem reach_after {w : Entry A V} (h : Branch (B w.1) w.2) (p : V) (e : Edge V) (v : V)
    (on : hits B v w=true) : hits B v (replace B p e w)=true := by
  let g := reroute p e w.2
  let T := reached (B w.1) (graft (B w.1) g)
  have k : closed T g := (graft_spec ..).2.2
  have oldPath : closed T w.2 := by
    intro u m r
    by_cases eq : u=e
    · subst u
      exact k (p,e.2) (.tail _ (.head _)) (k (e.1,p) (.head _) r)
    · exact k u (.tail _ (.tail _ (List.mem_filter.mpr ⟨m,decide_eq_true eq⟩))) r
  exact h.arise (fun _ k => root_hit _ _ k) oldPath on

theorem lift_grows (h : RowsOK B z l) (p : V) (e : Edge V) (u : 0≤q) :
    Extends B l (lift B p (e,q) l) :=
  fill_extends h.norm.1 u _ _ (fun _ => rfl)
    (fun _ m _ v k => reach_after (h.rooted _ m) p e v k)

theorem after_edge {w : Entry A V} {u : Edge V} (m : has u (replace B p e w)=true) :
    u=(e.1,p) ∨ u=(p,e.2) ∨ u ∈ w.2 ∧ u≠e := by
  have t := (graft_spec (B w.1) (reroute p e w.2)).2.1 (of_decide_eq_true m)
  simpa only [reroute,List.mem_cons,List.mem_filter,decide_eq_true_eq] using t

theorem lift_good (nn : ∀ x, 0 ≤ z x) (h : RowsOK B (patch z p e q) l) (s : Safe vs o r z p e q) :
    RowsOK B z (lift B p (e,q) l) := by
  let f := replace B p e
  have n := h.norm.1
  by_cases none : q=0
  · have b : patch z p e q=z := by funext x;unfold patch changeAt;rw [none];grind
    rw [b] at h
    have k : lift B p (e,q) l=l := by
      cases l with
      | nil => rfl
      | cons t l => obtain ⟨w,g⟩ := t;rw [lift];dsimp only;rw [fill,ite_eq_left (by grind)]
    rw [k];exact h
  have ep : e.1≠p := fun a => none (s.endpoints (.inl a))
  have pe : e.2≠p := fun a => none (s.endpoints (.inr a))
  have eq := ends (e:=e) (p:=p) z q ep pe
  refine ⟨normalized_fill _ _ h.norm,?_,?_⟩
  · intro t m
    obtain ⟨u,v,k⟩ := rows (has e) f q l t m
    rcases k with b|⟨_,b⟩
    · rw [b];exact h.rooted _ v
    · rw [b];exact (graft_spec _ _).1
  · intro w
    change Distribution.mass (fill (has e) f q l) (has w) ≤ z w
    have cap : Distribution.mass l (has w) ≤ patch z p e q w := h.cost w
    by_cases x : w=e
    · subst w
      have lost₀ (a) (_ : a ∈ l) (_ : has e a.1=true) : has e (f a.1)=false := by
        by_cases k : has e (f a.1)=true
        · have new := after_edge k
          rcases new with n|n|n
          · exact False.elim (pe (congrArg Prod.snd n))
          · exact False.elim (ep (congrArg Prod.fst n))
          · exact False.elim (n.2 rfl)
        · grind
      rw [eq.2.2] at cap
      apply Rat.le_trans (lost _ f n s.nn lost₀)
      have z₀ := nn e
      have z₁ := s.nn
      grind
    · by_cases b : w=(e.1,p) ∨ w=(p,e.2)
      · have a := fill_bound (has e) f n s.nn (has w)
        apply Rat.le_trans a
        rcases b with t|t
        · rw [t,eq.1] at cap;rw [t];grind
        · rw [t,eq.2.1] at cap;rw [t];grind
      · have a : patch z p e q w=z w := by
          unfold patch changeAt;grind
        rw [a] at cap
        apply Rat.le_trans _ cap
        apply no_more _ _ n s.nn
        intro v _ _ k
        rcases after_edge k with t|t|t
        · exact False.elim (b (.inl t))
        · exact False.elim (b (.inr t))
        · exact decide_eq_true t.1

end Offline2087.Split
