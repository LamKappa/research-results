import Candidate.Offline2087.ArcCode

namespace Offline2087.Split
open OnlineRTSP OnlineRTSP.Network OnlineRTSP.Bit OnlineRTSP.Stack

section
variable {V : Type} [DecidableEq V] [Codec V]
def recordCode (vs : List V) (t : Split.Record V) :=
  (Stored.save (Network.complete vs) t.before,t.data)
def loadSize (D : Nat) (T : Rat) := 8*(OnlineRTSP.width T+2*digits D)+7
def stateLimit (m n x : Nat) := 2*((m+x+1+1)*n+1)+1

omit [DecidableEq V] [Codec V] in
theorem paid_width {D : Nat} {T u : Rat} (d : 0<D) (f : IntegralAt D u) (n : 0 ≤ u)
    (m : u ≤ T) : Bit.width u ≤ loadSize D T :=
  Nat.le_trans (rwidth _).2 (Nat.add_le_add (Nat.mul_le_mul_left _ (f.size d n m)) (Nat.le_refl _))

theorem record_size {vs : List V} {o p : V} {z : Cap V} {r : V → Rat}
    {D : Nat} (a : Valid vs o z r) (d : 0<D) (f : lattice D z)
    (u : ∀ v, IntegralAt D (r v)) {l : Graph V} (n : l.length ≤ (Network.complete vs).length) :
    Bit.width (recordCode vs (report vs o r p z l)) ≤
      stateLimit (Bit.width (Network.complete vs)) (Network.complete vs).length
        (loadSize D (total vs z)) := by
  let q := scan vs o r p z l
  have g : Valid vs o q r := (scan_ok a p l).1
  obtain ⟨w,c⟩ := scan_state a f u p l
  have height {t : List (Edge V × Rat)} (h : ∀ e ∈ t, IntegralAt D e.2 ∧
      0 ≤ e.2 ∧ e.2 ≤ total vs z) (k : t.length ≤ (Network.complete vs).length) :
      Bit.width t ≤ (Bit.width (Network.complete vs)+loadSize D (total vs z)+1+1)*
        (Network.complete vs).length + 1 := by
    have b (e) (m : e ∈ t) : Bit.width e ≤
        Bit.width (Network.complete vs)+loadSize D (total vs z)+1 := by
      change Bit.width (e.1,e.2) ≤ _
      rw [width_pair]
      obtain ⟨k,t,r⟩ := h e m
      exact Nat.add_le_add (Nat.add_le_add (width_mem (Stored.all_edges vs a.full e.1))
        (paid_width d k t r)) (Nat.le_refl _)
    exact Nat.le_trans (width_list b)
      (Nat.add_le_add (Nat.mul_le_mul_left _ k) (Nat.le_refl _))
  have a₁ := height (t:=Stored.save (Network.complete vs) q) (by
    intro e m
    obtain ⟨y,k,rfl⟩ := List.mem_map.mp m
    exact ⟨w y,g.nn y,Rat.le_trans (total_bound g.nn g.full y) c⟩)
      (by rw [Stored.save_length];exact Nat.le_refl _)
  have a₂ := height (edit_width a f u p l) (by rw [edit_size];exact n)
  rw [report_spec,recordCode,width_pair,stateLimit]
  dsimp only;unfold q at a₁;omega
end

variable {I : Type} {n : I → Nat} {s : I → Expr} {V : I → Type}
    [cv : ∀ i, Codec (V i)] [dv : ∀ i, DecidableEq (V i)] [fv : ∀ i, Faithful (V i)]
    {vs : ∀ i, List (V i)} {z : ∀ i, Cap (V i)} {p o : ∀ i, V i}
    {r : ∀ i, V i → Rat} {D : I → Nat}

omit cv dv fv in
theorem bounded_money (d : Bounded n (fun i => digits (D i))) {T : I → Rat}
    (x : Ready n s T) : Bounded n (fun i => loadSize (D i) (T i)) :=
  ((Bounded.const n 8).times (x.ratBound.plus ((Bounded.const n 2).times d))).plus
    (Bounded.const n 7)

theorem record_program (pool : Pool n s vs) (origin : Calc n s o)
    (cap : Apply n s z) (rates : Apply n s r) (v : Calc n s p)
    (valid : ∀ i, Valid (vs i) (o i) (z i) (r i))
    (positive : ∀ i, 0<D i) (digitsD : Bounded n (fun i => digits (D i)))
    (amounts : ∀ i, lattice (D i) (z i)) (prices : ∀ i a, IntegralAt (D i) (r i a)) :
    Calc n s (fun i => recordCode (vs i)
      (report (vs i) (o i) (r i) (p i) (z i) (Network.complete (vs i)))) := by
  let l := fun i => Network.complete (vs i)
  let F := fun i t => recordCode (vs i) (report (vs i) (o i) (r i) (p i) (z i) t)
  have graph := pool.graph
  have z₀ : Calc n s (fun i => F i []) :=
    (graph.data.save cap).pair (show Calc n s (fun i => ([] : List (Edge (V i) × Rat)))
      from PT.const origin.input .tip)
  have amount : Ready n s (fun i => total (vs i) (z i)) := graph.data.sumOn cap
  have rBound := bounded_money digitsD amount
  have c := ((graph.bound.plus rBound).plus (Bounded.const n 1)).plus (Bounded.const n 1)
  have size := ((Bounded.const n 2).times
    ((c.times graph.unary.bound).plus (Bounded.const n 1))).plus (Bounded.const n 1)
  apply graph.data.scan F z₀
  · apply (size.reindex Visit.i).le
    intro j
    exact record_size (p:=p j.i) (valid j.i) (positive _) (amounts j.i) (prices j.i)
      (l:=j.prev) j.steps
  · intro y e last ctx
    let prev := fun j : Visit l => report (vs j.i) (o j.i) (r j.i) (p j.i) (z j.i) j.prev
    have points := pool.pull Visit.i ctx
    have G := graph.pull Visit.i ctx
    have f := G.lookup (f:=fun j => (prev j).before) last.fst (ctx.const (0:Rat)).calc
    have node := v.pull Visit.i ctx
    have x := delta_code points f (rates.pull Visit.i ctx) (origin.pull Visit.i ctx) node e
    have t := G.data.save (patch_code f node e x)
    exact (t.pair ((e.pair x.calc).cons last.snd)).same
      (fun j => by simp only [F,prev,report,List.foldl_append,List.foldl_cons,List.foldl_nil];rfl)

end Offline2087.Split
