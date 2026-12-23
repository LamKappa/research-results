import Candidate.BitBroaden
namespace OnlineRTSP.Bit
open Stack Network Route
variable {I J : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {pool X Y : ∀ i, List (V i)} {d : ∀ i, Space (V i)}
    {P : ∀ i, Rules (V i)} {N M : I → Nat} {a b : ∀ i, V i}
    {legs paths : ∀ i, Series (V i)} {p : ∀ i, Leg (V i)} {ticket : ∀ i, Route.Record (V i)}
    {z y : ∀ i, Plan (V i)} {rows : ∀ i, List (Plan (V i))} {bundle : ∀ i, Bundle (V i)}
    {height : ∀ i, V i → Rat} {sub : ∀ i, Solver (V i)}
    {j : I → Nat} {slot : ∀ i, Option (V i)}


def ids {U : Type} (l : List U) := none::l.map Option.some

theorem key_inside {U : Type} {l : List U} {v : U} (a : v ∈ l) : Option.some v ∈ ids l :=
  .tail _ (List.mem_map.mpr ⟨v,a,rfl⟩)

omit dv fv in
theorem Calc.addresses (h : Calc n s X) : Calc n s (fun i => ids (X i)) := by
  have blank : Calc n s (fun i => (none : Option (V i))) := PT.const h.input .tip
  exact blank.cons (h.map (fun _ => Option.some) (fun t _ => t.some))

omit dv fv in
theorem Calc.front (h : Calc n s X) (r : Apply n s height) (x : Calc n s a) :
    Calc n s (fun i => (X i).filter (side (height i) (a i))) := by
  have upper := (r.atArg x).use
  apply h.filter
  intro z v ctx
  exact ((r.pull Visit.i ctx).atArg v).use.ratLe (upper.pull Visit.i ctx)

omit dv fv in
theorem Calc.strip (h : Calc n s X) (r : Apply n s height) (x : Calc n s a) :
    Calc n s (fun i => Route.strip (X i) (height i) (a i)) := by
  unfold Route.strip
  have upper := (r.atArg x).use
  apply h.filter
  intro z v ctx
  exact (((r.pull Visit.i ctx).atArg v).use.ratLe (upper.pull Visit.i ctx)).not

omit dv fv in
theorem Calc.block (h : Calc n s X) (r : Apply n s height) (x : Calc n s slot) :
    Calc n s (fun i => Route.block (X i) (height i) (slot i)) := by
  apply x.option (fun i => Route.block (X i) (height i))
  · exact h.same (fun i => (block_full (X i) (height i)).symm)
  · exact fun p _ _ ctx u => (h.pull p ctx).front (r.pull p ctx) u

def allKeys {U : Type} (X : List U) (r : U → Rat) (k N M : Nat) :=
  Stored.save (ids X) (fun i => Route.keys (Route.block X r i) k N (room (Route.block X r i) N M))

def savedLevel {U : Type} [DecidableEq U] (P : Rules U) (X : List U) (r : U → Rat)
    (sub : Solver U) (k q N M j : Nat) :=
  Stored.save (ids X) (levels P X r sub k q N M j)

omit dv fv in
theorem MenuTime.allKeys (h : MenuTime n s pool P N M) (x : Calc n s X)
    (r : Apply n s height) (k : Nat) :
    Calc n s (fun i => Bit.allKeys (X i) (height i) k (N i) (M i)) := by
  unfold Bit.allKeys;apply x.addresses.save
  intro J z p j ctx u
  have data := h.pull p ctx
  exact ((x.pull p ctx).block (r.pull p ctx) u).keys data.count data.cap k

theorem level_width {U : Type} [Codec U] [DecidableEq U]
    {P : Rules U} {sub : Solver U} {pool : List U} (full : ∀ i, i ∈ pool) (safe : Safe P sub)
    (X : List U) (r : U → Rat) (k q N M j : Nat) :
    width (savedLevel P X r sub k q N M j) ≤ footprint (width (ids X))
      ((planLimit P pool X.length N+1)*width (allKeys X r (k+q) N M)+1) := by
  apply saved_width (Nat.le_refl _)
  intro i m
  have good := levels_safe (X:=X) (height:=r) (k:=k) (q:=q) (N:=N) (M:=M) safe j i
  apply Nat.le_trans (width_list (fun v h => plan_width full (good v h)
    (List.length_filter_le ..) (level_sizes h).2))
  have b : width (Route.keys (Route.block X r i) (k+q) N (room (Route.block X r i) N M))
      ≤ width (allKeys X r (k+q) N M) :=
    saved_at (fun i => Route.keys (Route.block X r i) (k+q) N (room (Route.block X r i) N M)) m
  have v := Nat.le_trans (level_length (P:=P) (sub:=sub) (index:=i)
    (X:=X) (height:=r) (k:=k) (q:=q) (N:=N) (M:=M) (j:=j))
    (Nat.le_trans (Nat.le_of_succ_le (width_length _)) b)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ v) (Nat.le_refl _)

end OnlineRTSP.Bit
