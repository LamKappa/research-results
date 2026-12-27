import Candidate.Offline2087.Circulation
import Candidate.Offline2087.ColorCode
namespace Offline2087.Color.System
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Polytope

variable {C V : Type} [DecidableEq C] [DecidableEq V] (a : System C V)
    (c : C → Edge V → Rat)
def rate (i : C) (w : Edge V → Rat) := a.edges.map (fun e => (xKey i e,w e))
def balances (i : C) (v : V) : List (LP.Row (Key C V)) :=
  [(a.rate i (Split.priceTo v),0),(a.rate i (fun e => (-1)*Split.priceTo v e),0)]
def charges (T : Rat) : LP.Row (Key C V) :=
  (a.labels.flatMap (fun i => a.rate i (c i)),T)
def extended (T : Rat) := a.rows++a.charges c T::
  a.labels.flatMap (fun i => a.vs.flatMap (a.balances i))
def routeAnswer (T : Rat) (B : Nat) :=
  LP.solveCuts a.vs a.keys (a.extended c T) a.cuts (yKey a.seed a.root) B
def route (T : Rat) (B : Nat) := (a.routeAnswer c T B).map (fun w => fromPoint (Stored.lookup 0 w))
def bill (q : Fraction C V) := sumOn a.labels (fun i => pay a.edges (q.X i) (c i))

structure Directed (T : Rat) (B : Nat) (q : Fraction C V) : Prop where
  resp : ∀ i v, 0≤q.Y i v ∧ q.Y i v≤a.bound i v
  complete : ∀ v, sumOn a.labels (fun i => q.Y i v)=a.want v
  cap : ∀ i e, 0≤q.X i e ∧ q.X i e≤(B:Rat)
  price : ∀ i, pay a.edges (q.X i) a.cost≤a.budget i
  rooted : ∀ i (S : V → Bool), (∀ x ∈ a.ports, S x=false) → ∀ v, S v=true →
    2*q.Y i v ≤ boundary a.edges (q.X i) S
  balanced : ∀ i, Split.Conserves a.vs (q.X i)
  paid : a.bill c q≤T

variable (z : Vec (Key C V))
omit [DecidableEq C] [DecidableEq V] in
theorem rate_eq (i : C) (w : Edge V → Rat) :
    LP.act (a.rate i w) z=pay a.edges ((fromPoint z).X i) w := by
  rw [LP.act,rate,sum_map];apply sumOn_congr;intro _ _
  exact Rat.mul_comm ..

omit [DecidableEq C] in
theorem two_rows (i : C) (v : V) :
    LP.holds (a.balances i v) z ↔ pay a.edges ((fromPoint z).X i) (Split.priceTo v)=0 := by
  have k : pay a.edges ((fromPoint z).X i) (fun e => (-1)*Split.priceTo v e)=
      (-1)*pay a.edges ((fromPoint z).X i) (Split.priceTo v) := by
    unfold pay;rw [←sum_left];apply sumOn_congr;intro e _;grind
  simp only [LP.holds,balances,List.forall_mem_cons,List.not_mem_nil,false_implies,
    implies_true,and_true,rate_eq,k]
  grind

omit [DecidableEq C] [DecidableEq V] in
theorem charges_eq (T : Rat) : LP.act (a.charges c T).1 z=a.bill c (fromPoint z) := by
  change sumOn (a.labels.flatMap (fun i => a.rate i (c i))) _=_
  rw [sum_flat];apply sumOn_congr
  exact fun _ _ => a.rate_eq ..

variable {a} {T : Rat} {B : Nat}
theorem extended_ok (h : a.Data) (bp : 0<B) :
    LP.fitting a.keys (a.extended c T) a.cuts B z ↔ a.Directed c T B (fromPoint z) := by
  have more : LP.holds (a.extended c T) z ↔ LP.holds a.rows z ∧ a.bill c (fromPoint z)≤T ∧
      ∀ i ∈ a.labels, ∀ v ∈ a.vs, LP.holds (a.balances i v) z := by
    simp only [extended,LP.holds,List.forall_mem_append,List.forall_mem_cons,List.forall_mem_flatMap,
      charges_eq] <;> rfl
  rw [LP.fitting,LP.ok,more,accounting,demands z h]
  constructor
  · rintro ⟨⟨cap,⟨b,s⟩,k,f⟩,cuts⟩
    refine ⟨fun i v => ⟨(cap _ (h.full (yKey i v))).1,(s _ (h.vs_full v)).2 i (h.labels_full _)⟩,
      fun v => (s _ (h.vs_full v)).1,fun i e => cap _ (h.full (xKey i e)),
      fun i => b i (h.labels_full _),cuts,?_,k⟩
    intro i v
    exact (two_rows ..).mp (f i (h.labels_full i) v (h.vs_full v))
  · intro u
    refine ⟨⟨?_,⟨fun i _ => u.price i,fun v _ =>
      ⟨u.complete v,fun i _ => (u.resp i v).2⟩⟩,u.paid,
      fun i _ v _ => (two_rows ..).mpr (u.balanced i v)⟩,u.rooted⟩
    rintro ⟨i,v,b⟩ _
    cases b with
    | some y => exact u.cap i (v,y)
    | none =>
      obtain ⟨p,q⟩ := u.resp i v
      have lo : 1≤(B:Rat) := by
        have t := Rat.natCast_le_natCast.mpr (show 1≤B by omega)
        rw [Rat.natCast_ofNat] at t;exact t
      refine ⟨p,Rat.le_trans q ?_⟩
      unfold bound;split <;> grind

theorem route_spec (h : a.Data) (bp : 0<B) (T : Rat) :
    match a.route c T B with
    | none => ¬∃ q, a.Directed c T B q
    | some q => a.Directed c T B q := by
  have t := h.model.solve (a.extended c T) (yKey a.seed a.root) B
  unfold route routeAnswer
  cases e : LP.solveCuts a.vs a.keys (a.extended c T) a.cuts (yKey a.seed a.root) B with
  | none =>
    rw [e] at t
    rintro ⟨q,p⟩
    exact t ⟨point q,(extended_ok c _ h bp).mpr (by rw [point_val];exact p)⟩
  | some w =>
    rw [e] at t
    exact (extended_ok c _ h bp).mp t
end Offline2087.Color.System
