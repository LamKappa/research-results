import Candidate.Offline2087.RSeries

namespace Offline2087.Completion
open OnlineRTSP OnlineRTSP.Network Dominance
variable {V E : Type} {p : Join.Instance V E} {l : List E} {vs : List V}

structure Cuts (p : Join.Instance V E) (l : List E) (z : E → R) : Prop where
  nn : ∀ e∈l, embed 0≤z e
  odd : ∀ c, Join.rhs p c=true → embed 1≤bill l (Join.cross p c) z

theorem Cuts.enlarged {z : E → R} (h : Cuts p l z) {q : E → Rat}
    (b : ∀ e, z e≤embed (q e)) : Join.Feasible p l q := by
  refine ⟨fun i m => (reflects ..).mp (le_trans (h.nn i m) (b i)),fun a u => ?_⟩
  apply (reflects ..).mp
  rw [←bill_embed]
  exact le_trans (h.odd _ u) (bill_mono _ (fun i _ => b i))

/-- The same finite combination for every labeled edge, including
parallel edges, for arbitrary *real* nonnegative odd-cut capacities. -/
theorem convex_join [DecidableEq V] [DecidableEq E] (all : ∀ v, v∈vs) (nd : vs.Nodup)
    (simple : l.Nodup) {z : E → R} (h : Cuts p l z) :
    ∃ (F : List (Join.Mask E)) (w : Join.Mask E → R),
      F.Nodup ∧ (∀ m∈F, Join.Solves p l m ∧ embed 0≤w m) ∧ series F w=embed 1 ∧
      ∀ e∈l, series F (fun m => if m e then w m else embed 0)≤z e := by
  obtain ⟨F⟩ := common_family p l
  obtain ⟨q,a,b⟩ := track_majorants z
  have u (n : Nat) : ∃ w, Probable F (q n) w := by
    obtain ⟨X,v⟩ := dominated all nd simple (h.enlarged (b n))
    exact fixed_rows F v
  let w (n : Nat) := Classical.choose (u n)
  have c (n : Nat) : Probable F (q n) (w n) := Classical.choose_spec (u n)
  obtain ⟨k,t,j,r⟩ := subsequence (q:=w) (l:=F.items) (fun n => (c n).1)
  refine ⟨F.items,t,F.nd,fun m e => ⟨F.valid _ e,(fixed 0).le (r _ e)
    (fun n => ((c (k n)).1 _ e).1)⟩,?_,?_⟩
  · exact ((tracks_sum (q:=fun n => w (k n)) r).congr
      (fun n => (c (k n)).2.1)).same_limit (fixed 1)
  · intro e m
    exact (tracks_bill (q:=fun n => w (k n)) r (fun g => g e)).le
      ((a e).thin j) (fun n => (c (k n)).2.2 _ m)

theorem infinite_choice {A : Type} {F : List A} {P : Nat → A → Prop}
    (h : ∀ N, ∃ n ≥ N, ∃ a∈F, P n a) :
    ∃ a∈F, ∀ N, ∃ n≥N, P n a := by
  induction F with
  | nil =>
    obtain ⟨_,_,_,t,_⟩ := h 0
    contradiction
  | cons x l ih =>
    by_cases e : ∀ N, ∃ n≥N, P n x
    · exact ⟨x,.head _,e⟩
    obtain ⟨k,t⟩ := Classical.not_forall.mp e
    apply Exists.imp (p:=fun a => a∈l ∧ ∀ N, ∃ n≥N, P n a) (fun a z => ⟨.tail _ z.1,z.2⟩)
    apply ih
    intro N
    obtain ⟨n,a,v,b,c⟩ := h (max N k)
    have u : v≠x := by intro r;subst v;exact t ⟨n,by omega,c⟩
    exact ⟨n,by omega,v,(List.mem_cons.mp b).resolve_left u,c⟩

/-- A real price vector also has an affordable genuine join. One mask
is used along arbitrarily late rational approximations. -/
theorem affordable_join [DecidableEq V] [DecidableEq E] (all : ∀ v, v∈vs) (nd : vs.Nodup)
    (simple : l.Nodup) {z c : E → R} (h : Cuts p l z) (cost : ∀ e∈l, embed 0≤c e) :
    ∃ f, Join.Solves p l f ∧ bill l f c≤series l (fun e => z e*c e) := by
  obtain ⟨F⟩ := common_family p l
  obtain ⟨q,a,b⟩ := track_majorants z
  obtain ⟨w,t,u⟩ := track_majorants c
  have k (n : Nat) :
      ∃ m∈F.items, Join.bill l m (w n)≤Join.weight l (q n) (w n) := by
    obtain ⟨f,s,d⟩ := Join.joins_below all nd simple (h.enlarged (b n))
      (w:=w n) (fun e v => (reflects ..).mp (le_trans (cost e v) (u n e)))
    rw [Join.sum_mask] at d
    refine ⟨F.name f,F.included _ s,?_⟩
    have eq : Join.bill l (F.name f) (w n)=Join.bill l f (w n) :=
      sumOn_congr _ (fun e r => by unfold Join.chooseOn;rw [F.agree _ e r])
    rw [eq];exact d
  obtain ⟨f,n,d⟩ := infinite_choice (F:=F.items)
    (P:=fun r m => Join.bill l m (w r)≤Join.weight l (q r) (w r))
    (fun r => ⟨r,by omega,k r⟩)
  refine ⟨f,F.valid f n,?_⟩
  exact cofinal (tracks_bill (l:=l) (q:=w) (fun i _ => t i) f)
    (tracks_sum (l:=l) (q:=fun r e => q r e*w r e) (fun i _ => (a i).mul (t i))) d
end Offline2087.Completion
