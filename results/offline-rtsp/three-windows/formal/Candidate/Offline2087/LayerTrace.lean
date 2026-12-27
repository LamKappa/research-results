import Candidate.Offline2087.Prune
import Candidate.Offline2087.DOne

/-! Supply chargeability from the two permitted forms of an individual
positive interval. The proof uses no per-pruned-tree degree assumption. -/
namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network Payment
variable {V : Type} [DecidableEq V]
variable {vs : List V} {o : V} {g b a : Graph V}

theorem in_extend (e : Edge V) (g b : Graph V) :
    e ∈ extend g b ↔ e ∈ g ∨ e ∈ b := by
  simp only [extend,extra,List.mem_append,List.mem_filter,decide_eq_true_eq];grind

theorem extend_nd (u : g.Nodup) (v : b.Nodup) : (extend g b).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨u,v.filter _,?_⟩
  intro x m y h
  have k := (List.mem_filter.mp h).2
  intro eq;subst y
  exact (of_decide_eq_true k) m

theorem sub_extend {u v : Graph V} (h : u ⊆ g) (i : v ⊆ b) : extend u v ⊆ extend g b := by
  intro e m
  rw [in_extend] at m ⊢;exact m.imp (fun k => h k) (fun k => i k)

theorem sparse_union (p : Sparse vs g 1) (diff : (extra g b).length ≤ 1) :
    Sparse vs (extend g b) 0 := by
  intro S k
  rw [extend,internal_append,Rat.add_zero]
  have t : internal (extra g b) S ≤ 1 := by
    apply Rat.le_trans (sumOn_mono _ (fun e _ => bit_max (endsIn S e)))
    rw [sumOn_constant,Rat.mul_one]
    have m := Rat.natCast_le_natCast.mpr diff
    rwa [Rat.natCast_ofNat] at m
  exact Rat.le_trans (Rat.add_le_add_left.mpr t) (p _ k)

structure Trial (V : Type) where
  bought : Graph V
  asleep : List (Side V)
def Trial.out (u : Trial V) := prune u.asleep u.bought

structure Spanning (vs : List V) (o : V) (t : Trial V) : Prop where
  clean : t.bought.Nodup
  graph : attached [o] t.bought
  spans : ∀ v, v ∈ o::vertices t.bought
  sparse : Sparse vs t.bought 1

structure Snapshot (vs : List V) (G : Graph V) (a awake : List (Side V)) : Prop where
  partitioned : partition vs (a++awake)
  solid : ∀ C ∈ a++awake, PackedRank vs G C

structure SplitLayer {o : V} (vs : List V) (t u : Trial V) (s : Segment V) : Prop where
  left : ∃ q, q ⊆ t.asleep ∧ Snapshot vs t.bought s.active q
  both :
    ((extra t.bought u.bought).length ≤ 1 ∧
      ∃ q, q ⊆ t.asleep ∧ q ⊆ u.asleep ∧ Snapshot vs t.bought s.active q) ∨
    (u.bought.Perm t.bought ∧
      ∃ q z : List (Side V), q ⊆ t.asleep ∧ q ⊆ u.asleep ∧ z.length ≤ 2 ∧
        (∀ C ∈ z, C o=false) ∧ Snapshot vs t.bought (s.active++q) z)

variable {t u : Trial V} {s : Segment V} {p : V → Rat} {lam : Rat}
    {z : List (Lot V)} {l : List (Segment V)} {cost : Edge V → Rat}

omit [DecidableEq V] in
theorem Trial.sub (t : Trial V) : t.out.Sublist t.bought := prune_sub ..

structure Limit (vs : List V) (o : V) (p : V → Rat) (z : List (Lot V))
    (cost : Edge V → Rat) (lam : Rat) (t : Trial V) : Prop extends Spanning vs o t where
  tight : ∀ e ∈ t.bought, load z e=cost e
  closed : ∀ C ∈ t.asleep, Saturated vs o p z lam C

theorem Limit.pruned (h : Limit vs o p z cost lam t) (q : Budget vs o z p lam) :
    Pruned vs o p z lam t.asleep t.out := by
  apply prune_steps _ q h.closed h.graph _ (Nat.le_refl _)
  have nil : absent o t.bought = fun _ => false := by
    funext v;exact decide_eq_false (fun k => k (h.spans v))
  rw [nil]
  exact saturation_union q [] (by simp)

omit [DecidableEq V] in
theorem Limit.nd (h : Limit vs o p z cost lam t) : t.out.Nodup :=
  h.clean.sublist t.sub

theorem seenGraph (g : Graph V) (o : V) :
    ∀ e ∈ g, absent o g e.1=false ∧ absent o g e.2=false := by
  intro e m;obtain ⟨a,b⟩ := endpoints _ _ m
  simp [absent,a,b]

theorem left_layer (all : ∀ v, v ∈ vs) (snap : SplitLayer (o:=o) vs t u s)
    (a : Limit vs o p z cost lam t) (q : Budget vs o z p lam) :
    sumOn s.active (degree t.out) ≤ 2*sumOn s.active (live vs (absent o t.out)) := by
  obtain ⟨L,h,w⟩ := snap.left
  have e := a.pruned q
  refine layer (awake:=s.active) (sleeping:=L) (loose:=[]) (all o) (by
    rw [List.append_nil];exact w.partitioned) (fun _ _ => ⟨all _,all _⟩)
    t.sub.subset a.nd (by rw [List.append_nil];exact w.solid) a.sparse e.rooted ?_
    (by simp) (by change (0:Rat) ≤ _;decide +kernel)
  exact fun C m => stable_low e.rooted (a.closed C (h m)).1 (e.stable C (h m)) vs

theorem both_layer (all : ∀ v, v ∈ vs) (snap : SplitLayer (o:=o) vs t u s)
    (a : Limit vs o p z cost lam t) (d : Limit vs o p z cost lam u)
    (q : Budget vs o z p lam) :
    sumOn s.active (degree (extend t.out u.out)) ≤
      2*sumOn s.active (live vs (absent o (extend t.out u.out))) := by
  have e := a.pruned q
  have v := d.pruned q
  have stable (C) (left : C ∈ t.asleep) (right : C ∈ u.asleep) :=
    union_stable e.rooted v.rooted a.nd d.nd (a.closed C left).1 (e.stable C left)
      (v.stable C right) vs
  have clean := extend_nd a.nd d.nd
  have touch := extra_attached e.rooted v.rooted
  have sub := sub_extend t.sub.subset u.sub.subset
  rcases snap.both with ⟨diff,L,h,k,w⟩ | ⟨eq,L,Z,h,k,len,away,w⟩
  · refine layer (awake:=s.active) (sleeping:=L) (loose:=[]) (all o)
      (by rw [List.append_nil];exact w.partitioned) (fun _ _ => ⟨all _,all _⟩)
      sub clean ?_ (sparse_union a.sparse diff) touch (fun C m => stable C (h m) (k m))
      (by simp) (by change (0:Rat) ≤ _;decide +kernel)
    rw [List.append_nil]
    intro C m
    exact Rat.le_trans (w.solid C m)
      (Rat.add_le_add_right.mpr (internal_le (fun _ t => List.mem_append_left _ t) a.clean C))
  · have below : extend t.out u.out ⊆ t.bought := by
      intro i m
      have k := sub m
      rw [in_extend] at k
      exact k.elim id (fun h => eq.mem_iff.mp h)
    refine layer (awake:=s.active) (sleeping:=L) (loose:=Z) (all o)
      w.partitioned (fun _ _ => ⟨all _,all _⟩) below clean w.solid a.sparse
      touch (fun C m => stable C (h m) (k m)) away ?_
    have := Rat.natCast_le_natCast.mpr len
    rw [Rat.natCast_ofNat] at this;grind

end Offline2087.Quota
