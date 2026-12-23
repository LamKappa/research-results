import StaticCore.ForestState

namespace OnlineRTSP.Network
variable {V : Type}

def Agrees (vs : List V) (color : V → Bool) (p : Marking V) :=
  ∀ i ∈ vs, ∀ j ∈ vs, p.label i=p.label j → color i=color j

def ConstantOn (x : V → Bool) (es : Graph V) := ∀ e ∈ es, x e.1=x e.2

def Covers (vs roots : List V) (es : Graph V) :=
  ∀ x : V → Bool, (∀ i ∈ roots, x i=true) → ConstantOn x es → ∀ i ∈ vs, x i=true

def Local (vs : List V) (l : Graph V) := ∀ e ∈ l, Within vs e

variable [DecidableEq V] {vs roots : List V} {r : V}

theorem settled_start {x : V → Bool} (root : r ∈ roots)
    (constant : ∀ i ∈ roots, x i=true) : Agrees vs x (startLabels vs roots r) := by
  intro i _ j _ same
  have p := constant i
  have q := constant j
  simp only [startLabels] at same
  grind

theorem coalesce {p : Marking V} {e : Edge V} {x : V → Bool}
    (m : Within vs e) (eq : x e.1=x e.2) (a : Agrees vs x p) :
    Agrees vs x (link r p e) := by
  intro i u j v same
  have rect := a i u j v
  have il := a i u _ m.1
  have ir := a i u _ m.2
  have jl := a j v _ m.1
  have jr := a j v _ m.2
  simp only [link,lose,keep] at same
  grind

def cheapestEdge (w : Edge V → Rat) : Graph V → Option (Edge V)
  | [] => none
  | a::l => some (cheapest w a l)

def kruskal (vs : List V) (r : V) (w : Edge V → Rat) :
    Nat → Marking V → Graph V
  | 0,_ => []
  | n+1,p =>
    match cheapestEdge w (menu vs p) with
    | none => []
    | some e => e :: kruskal vs r w n (link r p e)

theorem step_selected {p : Marking V} (ok : Recognized vs roots r p) {n : Nat}
    (count : p.free.length=n+1) (w : Edge V → Rat) :
    ∃ e, cheapestEdge w (menu vs p) = some e ∧
      Within vs e ∧ different p e ∧
      ∀ f, Within vs f → different p f → w e ≤ w f := by
  have h := menu_has ok (by intro v;rw [v,List.length_nil] at count;omega)
  cases v : menu vs p with
  | nil => contradiction
  | cons a l =>
    have m : cheapest w a l ∈ menu vs p := v.symm ▸ cheapest_mem w a l
    have ⟨f,g⟩ := selectable.mp m
    refine ⟨_,rfl,f,g,?_⟩
    intro u z d
    apply cheapest_le
    rw [←v];exact selectable.mpr ⟨z,d⟩

theorem spans {p : Marking V} (ok : Recognized vs roots r p) (n : Nat)
    (count : p.free.length=n) (w : Edge V → Rat) :
    let graph := kruskal vs r w n p
    Local vs graph ∧ graph.length=n ∧
    ∀ x : V → Bool, x r=true → Agrees vs x p → ConstantOn x graph → ∀ i ∈ vs, x i=true := by
  induction n generalizing p with
  | zero =>
    refine ⟨by simp [Local,kruskal],rfl,?_⟩
    intro x xr c _ i m
    have e := ok.cover i m
    rw [List.length_eq_zero_iff.mp count] at e
    exact (c _ m _ (ok.included ok.root) ((e.resolve_right (by simp)).trans
      (ok.rootLabel r ok.root).symm)).trans xr
  | succ n ih =>
    obtain ⟨e,v,m,d,_⟩ := step_selected ok count w
    obtain ⟨z,t⟩ := linked ok m d
    obtain ⟨local',size,final⟩ := ih z (by omega)
    rw [kruskal,v]
    refine ⟨?_,by simp [size],?_⟩
    · intro u a
      rcases List.mem_cons.mp a with rfl|a
      · exact m
      · exact local' u a
    · intro x xr h good
      exact final x xr (coalesce m (good e (.head _)) h)
        (fun u v => good u (.tail _ v))

def rootedForest (vs roots : List V) (r : V) (w : Edge V → Rat) :=
  let p := startLabels vs roots r
  kruskal vs r w p.free.length p

theorem rooted_spans (root : r ∈ roots) (incl : roots ⊆ vs)
    (nd : vs.Nodup) (w : Edge V → Rat) :
    let H := rootedForest vs roots r w
    Local vs H ∧ H.length=(vs.filter fun i => decide (i ∉ roots)).length ∧
    Covers vs roots H := by
  obtain ⟨loc,sz,c⟩ := spans (start_valid root incl nd) _ rfl w
  exact ⟨loc,sz,fun x t e => c x (t r root) (settled_start root t) e⟩

end OnlineRTSP.Network
