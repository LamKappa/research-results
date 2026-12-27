import Candidate.Offline2087.Lift
namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network Quota Distribution
variable {V A : Type} [DecidableEq V] {B : Roots A V} {l m : Rows A V}
    {z : Cap V} {p u : V} {b : Rat}

def fits (B : Roots A V) (p u : V) (w : Entry A V) := hits B u w && !(hits B p w)
def attach (p u : V) (w : Entry A V) : Entry A V := (w.1,(u,p)::w.2)
def room (B : Roots A V) (b : Rat) (z : Cap V) (p u : V) (l : Rows A V) :=
  min (z (u,p)-used l (u,p)) (max 0 (b-covered B l p))
def addLeaf (B : Roots A V) (b : Rat) (z : Cap V) (p : V) (l : Rows A V) (u : V) :=
  fill (fits B p u) (attach p u) (room B b z p u l) l
def leaves (B : Roots A V) (b : Rat) (z : Cap V) (p : V) (l : Rows A V) (vs : List V) :=
  vs.foldl (addLeaf B b z p) l

theorem availability (n : positive l) (B : Roots A V) (p u : V) :
    covered B l u ≤ covered B l p + Distribution.mass l (fits B p u) := by
  unfold covered Distribution.mass
  rw [←sumOn_add]
  apply sumOn_mono;intro a k;have := n a k;unfold fits;grind

theorem fits_iff (B : Roots A V) (p u : V) (w : Entry A V) :
    fits B p u w = true ↔ hits B u w=true ∧ hits B p w=false := by
  rw [fits,Bool.and_eq_true];grind

theorem RowsOK.room_nn (h : RowsOK B z l) (p u : V) (b : Rat) : 0 ≤ room B b z p u l := by
  have := h.cost (u,p)
  unfold room;grind

theorem addLeaf_ok (h : RowsOK B z l) (p u : V) (b : Rat) :
    RowsOK B z (addLeaf B b z p l u) ∧ Extends B l (addLeaf B b z p l u) := by
  have n := h.room_nn p u b
  refine ⟨⟨normalized_fill _ _ h.norm,?_,?_⟩,?_⟩
  · intro t m
    obtain ⟨x,k,q⟩ := rows _ _ _ _ t m
    have v := h.rooted x k
    rcases q with a|⟨w,a⟩
    · rw [a];exact v
    · rw [a]
      have z := (fits_iff ..).mp w
      exact Branch.grow v z.1 z.2
  · intro e
    by_cases m : e=(u,p)
    · subst e
      have a := fill_bound (fits B p u) (attach p u) h.norm.1 n (has (u,p))
      apply Rat.le_trans a
      change used l (u,p)+room B b z p u l ≤ _
      unfold room;grind
    · apply Rat.le_trans _ (h.cost e)
      apply no_more _ _ h.norm.1 n
      intro w _ _ k
      exact decide_eq_true ((List.mem_cons.mp (of_decide_eq_true k)).resolve_left m)
  · apply fill_extends h.norm.1 n (fits B p u) (attach p u) (fun _ => rfl)
    exact fun _ _ _ v m => larger _ (fun _ k => .tail _ k) m

theorem addLeaf_contains (h : RowsOK B z l) (b : Rat) (p u : V) (e : Edge V) :
    used l e ≤ used (addLeaf B b z p l u) e := by
  apply kept _ _ h.norm.1 (h.room_nn p u b)
  intro w _ _ k
  have t : e ∈ w.1.2 := of_decide_eq_true k
  exact decide_eq_true (.tail _ t)

theorem fills (h : RowsOK B z l)
    (ready : 0 < z (u,p) → b ≤ covered B l u)
    (miss : covered B (addLeaf B b z p l u) p < b) :
    z (u,p) ≤ used (addLeaf B b z p l u) (u,p) := by
  by_cases pos : 0 < z (u,p)
  · let m := addLeaf B b z p l u
    let q := room B b z p u l
    have z' : covered B l p < b := by
      have := (addLeaf_ok h p u b).2.coverage p;grind
    have available := availability h.norm.1 B p u
    have g := ready pos
    have val : min q (Distribution.mass l (fits B p u)) = q := by unfold q room;grind
    have n := h.room_nn p u b
    have got : covered B l p+q ≤ covered B m p := by
      have ok (a) (_ : a ∈ l) (e : fits B p u a.1=true) :
          hits B p a.1=false ∧ hits B p (attach p u a.1)=true :=
        ⟨((fits_iff ..).mp e).2,head_hit _ (e:=(u,p)) (.head _)⟩
      have k := won _ _ h.norm.1 n _ ok
      rw [val] at k;exact k
    have got' : used l (u,p)+q ≤ used m (u,p) := by
      have ok (a) (_ : a ∈ l) (e : fits B p u a.1=true) :
          has (u,p) a.1=false ∧ has (u,p) (attach p u a.1)=true := by
        have w := ((fits_iff ..).mp e).2
        refine ⟨decide_eq_false ?_,decide_eq_true (.head _)⟩
        intro mem
        have k : hits B p a.1=true := head_hit _ (e:=(u,p)) mem
        grind
      have k := won _ _ h.norm.1 n _ ok
      rw [val] at k;exact k
    change covered B m p < b at miss
    change z (u,p) ≤ used m _
    unfold q room at got got'
    grind
  · have n := (addLeaf_ok h p u b).1.norm.1
    have t : 0 ≤ used (addLeaf B b z p l u) (u,p) := mass_nn n _
    grind

theorem leaves_ok (h : RowsOK B z l) (p : V) (b : Rat) (vs : List V) :
    RowsOK B z (leaves B b z p l vs) ∧ Extends B l (leaves B b z p l vs) ∧
    ∀ e, used l e ≤ used (leaves B b z p l vs) e := by
  induction vs generalizing l with
  | nil => exact ⟨h,Extends.refl ..,fun _ => Rat.le_refl⟩
  | cons u s ih =>
    obtain ⟨ok,ext⟩ := addLeaf_ok h p u b
    obtain ⟨a,c,s⟩ := ih ok
    exact ⟨a,ext.trans c,fun e => Rat.le_trans (addLeaf_contains h b p u e) (s e)⟩

theorem exhaust_in (h : RowsOK B z l) (p : V) (b : Rat) (vs : List V)
    (ready : ∀ u, u≠p → 0<z (u,p) → b ≤ covered B l u)
    (miss : covered B (leaves B b z p l vs) p < b) :
    ∀ u ∈ vs, u≠p → z (u,p) ≤ used (leaves B b z p l vs) (u,p) := by
  induction vs generalizing l with
  | nil => simp
  | cons x vs ih =>
    obtain ⟨ok,n⟩ := addLeaf_ok h p x b
    have z' := leaves_ok ok p b vs
    intro u m e
    rcases List.mem_cons.mp m with q|q
    · subst u
      have t : covered B (addLeaf B b z p l x) p < b := by
        have p₁ := z'.2.1.coverage p
        change covered B (leaves B b z p (addLeaf B b z p l x) vs) p < b at miss
        grind
      exact Rat.le_trans (fills h (ready x e) t) (z'.2.2 _)
    · exact ih ok (fun v k j => Rat.le_trans (ready v k j) (n.coverage v)) miss u q e

end Offline2087.Split
