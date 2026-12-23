import StaticCore.CutBound
namespace OnlineRTSP.Network

variable {V : Type} [DecidableEq V] {vs roots : List V} {r : V}

/-- If every cut of a rooted component is met, deleting the first edge
    and identifying its ends preserves that property. -/
def Bridges (vs roots : List V) (p : Marking V) (l : Graph V) :=
  ∀ c : V → Bool, (∀ i ∈ roots, c i=true) → Agrees vs c p → ConstantOn c l →
    ∀ i ∈ vs, c i=true

omit [DecidableEq V] in
theorem zero_free {p : Marking V} (ok : Recognized vs roots r p)
    (input : Bridges vs roots p []) : p.free=[] := by
  cases e : p.free with
  | nil => rfl
  | cons d ds =>
    have m : d ∈ p.free := by rw [e];exact .head _
    obtain ⟨i,t,h⟩ := ok.used d m
    classical
    let c := fun j => decide (p.label j=r)
    have all := input c (fun j u => decide_eq_true (ok.rootLabel j u))
      (fun a _ b _ eq => by simp [c,eq]) (by intro a u;contradiction)
    have same : p.label i=r := of_decide_eq_true (all i t)
    exact False.elim (ok.excluded ((h.symm.trans same) ▸ m))

theorem after_link {p : Marking V} {e : Edge V} {l : Graph V}
    (input : Bridges vs roots p (e::l)) (loc : Within vs e) :
    Bridges vs roots (link r p e) l := by
  intro c root agree cover
  apply input c root
  · intro a m b n eq
    exact agree _ m _ n (by simp [link,eq])
  · intro f h
    rcases List.mem_cons.mp h with rfl|h
    · apply agree _ loc.1 _ loc.2
      simp only [link,keep,lose];grind
    · exact cover f h

theorem unit_drop {p : Marking V} (r : V) (e : Edge V) (l : Graph V) :
    mass (link r p e) l (fun _ => 1) ≤ mass p l (fun _ => 1) := by
  apply sumOn_mono;intro f _
  by_cases q : different (link r p e) f
  · have b := remains_different _ _ _ _ q
    unfold different at q b;unfold gate;grind
  · unfold different at q;unfold gate;grind

theorem lower_count {p : Marking V} {l : Graph V}
    (ok : Recognized vs roots r p) (loc : Local vs l)
    (input : Bridges vs roots p l) :
    (p.free.length:Rat) ≤ mass p l (fun _ => 1) := by
  induction l generalizing p with
  | nil => rw [zero_free ok input,List.length_nil];exact Rat.le_refl
  | cons e l ih =>
    have m := loc e (.head _)
    have inside : Local vs l := fun u h => loc u (.tail _ h)
    change _ ≤ gate p e 1+mass p l (fun _ => 1)
    by_cases d : different p e
    · obtain ⟨a,h⟩ := linked ok m d
      have u := ih a inside (after_link input m)
      have b := unit_drop (p:=p) r e l
      have z := congrArg (fun n : Nat => (n:Rat)) h
      rw [Rat.natCast_add] at z
      rw [gate,ite_eq_right d];grind
    · have same : p.label e.1=p.label e.2 := by unfold different at d;grind
      have c : Bridges vs roots p l := by
        intro x all agree keep
        apply input x all agree
        intro a mem
        rcases List.mem_cons.mp mem with rfl|u
        · exact agree _ m.1 _ m.2 same
        · exact keep a u
      rw [gate,ite_eq_left same,Rat.zero_add];exact ih ok inside c

theorem tree_point {l : Graph V} (loc : Local vs l) (c : Covers vs roots l) (r : V) :
    Fractional vs roots r l (fun _ => 1) :=
  ⟨loc,fun _ _ => by grind,fun _ h => lower_count h loc (fun x a _ => c x a)⟩

theorem tree_minimal {l : Graph V} (root : r ∈ roots) (inc : roots ⊆ vs)
    (nd : vs.Nodup) (loc : Local vs l) (c : Covers vs roots l)
    {w : Edge V → Rat} (nn : ∀ e, Within vs e → 0 ≤ w e) :
    sumOn (rootedForest vs roots r w) w ≤ sumOn l w := by
  have u := forest_cost (tree_point loc c r) root inc nd nn
  simpa only [pay,Rat.one_mul] using u

theorem necessary_edges {l : Graph V} (root : r ∈ roots) (inc : roots ⊆ vs)
    (nd : vs.Nodup) (loc : Local vs l) (c : Covers vs roots l) :
    (vs.filter fun i => decide (i ∉ roots)).length ≤ l.length := by
  have cost := tree_minimal root inc nd loc c (w:=fun _ => 1) (fun _ _ => by grind)
  simp only [sumOn_constant,Rat.mul_one,Rat.natCast_le_natCast] at cost
  rw [(rooted_spans root inc nd _).2.1] at cost
  exact cost

end OnlineRTSP.Network
