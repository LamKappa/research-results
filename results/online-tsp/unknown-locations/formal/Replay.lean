import Canonical
namespace UnknownLocations.Observed
open OnlineRTSP.Stack OnlineRTSP.Bit Cost
open OnlineRTSP (Machine Poly putNat Bits)

-- The entire calendar is an input to the *static replay*. The observer's
-- behavior must still satisfy the separate prefix and execution conditions.
def ids (Z : List Job → Log) (A : List Job) := (Z A).order.map Job.id

def Replay (Z : List Job → Log) :=
  ∃ (vm : Machine) (q : Poly), ∀ A, Calendar A → ∃ t,
    vm.Sends (bytes A) t ((ids Z A).flatMap putNat) ∧ t ≤ q.atN (bytes A).length

variable {I : Type} {n : I → Nat} {s : I → Expr}
    {u : I → List Job} {Z : List Job → Log} {β : Rat}

theorem row_lookup {l : List Job} {a : Job} {i : Nat} (h : Rows i l) (m : a ∈ l) :
    l[a.id-(i+1)]? = some a := by
  induction h with
  | nil => simp at m
  | @push j b xs eq _ hx ih =>
    rcases List.mem_cons.mp m with e|e
    · subst a;rw [eq,Nat.sub_self];rfl
    · have gt := (hx.item e).1
      rw [show a.id-(j+1)= a.id-(j+1+1)+1 by omega,List.getElem?_cons_succ]
      exact ih e

theorem restore_order (h : Necessary Z β) {A : List Job} (m : Calendar A) :
    (ids Z A).map (fun i => ((depot::A)[i]?).getD depot) = (Z A).order := by
  rw [ids,List.map_map]
  apply Eq.trans _ (List.map_id _)
  apply List.map_congr_left
  intro j hj
  have mem := (h.feasible _ m).1.subset hj
  have lt := (m.rows.item mem).1
  have get : (depot :: A)[j.id]? = some j := by
    rw [show j.id = (j.id-(0+1))+1 by omega,List.getElem?_cons_succ]
    exact row_lookup m.rows mem
  simp [get]

theorem simulate (h : Necessary Z β) (r : Replay Z)
    (data : Ready n s u) (m : ∀ i, Calendar (u i)) :
    Ready n s (fun i => (Z (u i)).order) := by
  obtain ⟨vm,q,go⟩ := r
  have stream : Ready n s (fun i => bytes (u i)) := data.serial
  have raw : Ready n s (fun i => (ids Z (u i)).flatMap putNat) :=
    Sim.simulate (m:=vm) stream (stream.unary.poly q) (fun i => go _ (m i))
  have num : Unary n s (fun i => (ids Z (u i)).length) := by
    have he : (fun i => (ids Z (u i)).length) = (fun i => (u i).length) := by
      funext i; rw [ids,List.length_map,(h.feasible _ (m i)).1.length_eq]
    rw [he]; exact data.unary
  have size (x : Nat) : width x + 1 ≤ 12*(putNat x).length := by
    rw [OnlineRTSP.size_putNat]
    have := (width_nat x).2;omega
  have more : Ready n s (fun i => (ids Z (u i)).flatMap putNat ++ ([] : Bits)) :=
    raw.same (fun _ => (List.append_nil _).symm)
  have dec := Ready.scan OnlineRTSP.takeNat_put size (PolyTime.id.asReady.takeNat) more num
  have sub : Ready n s (fun i => (ids Z (u i)).map (fun k => ((depot::u i)[k]?).getD depot)) := by
    apply dec.fst.mapWith
    intro z a ctx
    exact ((((data.const depot).cons data).inMap ctx).index a).fromOpt (a.const depot)
  exact sub.same (fun i => restore_order h (m i))

abbrev Index := {a : List Job // Calendar a}
theorem record_replay
    (data : Ready (fun a : Index => width a.val) (fun a => encode a.val) (fun a => (Z a.val).order)) :
    Replay Z := by
  have answer : Ready (fun i : Index => width i.val) (fun i => encode i.val)
      (fun i => (ids Z i.val).flatMap putNat) :=
    (data.mapWith (fun _ => Job.id) (fun x _ => (job x).fst)).flatMap (fun x _ => x.putNat)
  obtain ⟨code,q,run⟩ := answer
  refine ⟨emit (.seq code finalWrite),12*q+4,?_⟩
  intro l ok
  obtain ⟨k,h,b⟩ := run ⟨l,ok⟩
  have t := h [] [] [] [] []
  simp only [List.append_nil] at t
  let out := (ids Z l).flatMap putNat
  change Steps code (initStore (bytes l)) k (clean out) at t
  refine ⟨_,emit_sends (.seq t (output_bits out)),?_⟩
  change OnlineRTSP.Stack.weight (encode l) + OnlineRTSP.Stack.weight (bitsTree out) + k ≤
    q.atN (bytes l).length at b
  change k+(1+(writeCost out+unwindTime true out))+1 ≤ 12*q.atN (bytes l).length+4
  have := tree_width out
  have := unwind_bound true out
  have := write_bound out
  omega
end UnknownLocations.Observed
