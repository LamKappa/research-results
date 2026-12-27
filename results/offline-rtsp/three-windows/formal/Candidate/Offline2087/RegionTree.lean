import Candidate.Offline2087.RegionMarks
import Candidate.Offline2087.PortPad
namespace Offline2087.Blocks.Region
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {b : Region C V} {g : Routes C V} {q : Post C V} {u : List Nat}
    {i j : C} {x y : V} {e : Edge V} {B K M N : Nat}
omit [DecidableEq C] in
theorem Setup.root (a : b.Setup) : b.center∈b.terms := a.mem.mpr (.inr a.portal)
omit [DecidableEq C] in
theorem Setup.connect (a : b.Setup) : Covers b.terms [b.center] b.spine := a.geometry.edges.2.2

omit [DecidableEq C] in
theorem Setup.attached (a : b.Setup) : Quota.attached [b.center] b.spine := by
  intro S u z e m
  have k := a.connect S u z
  have v : Within b.terms e := a.geometry.edges.2.1 _ m
  exact ⟨k _ v.1,k _ v.2⟩

omit [DecidableEq C] in
theorem Setup.span (a : b.Setup) : b.D ≤ 2*b.P := by
  have p := pack_double a.attached
  have c : Covers b.terms [b.center] (b.spine++b.spine) :=
    fun S u z => a.connect S u (fun e m => z e (List.mem_append_left _ m))
  have s : Local b.terms b.spine := a.geometry.edges.2.1
  obtain ⟨w,_,_,q⟩ := euler_walk (local_union s s) c (even_loop _ p.even)
  have k := distance_bound b.f.d b.far (w.includes _ (a.mem.mpr (.inl rfl)))
  rw [w.ends,b.f.d.symm b.far b.center,Network.length,q (fare b.f.d) b.f.d.symm,sum_append] at k
  unfold D P;grind

omit [DecidableEq C] in
theorem Setup.solid (a : b.Setup) (k : x ∈ b.terms) : b.project x=x := ite_eq_left (a.terms k)

omit [DecidableEq C] in
theorem Setup.bridge (a : b.Setup) : Covers b.ports [b.center] b.tree := by
  intro S t c v m
  rcases List.mem_append.mp m with k|k
  · exact a.connect S t (fun e q => c e (List.mem_append_left _ q)) _
      (a.mem.mpr (.inr k))
  have p : S b.center=S v := c (b.center,v)
    (List.mem_append_right _ (List.mem_map.mpr ⟨v,k,rfl⟩))
  exact p.symm.trans (t _ (.head _))

omit [DecidableEq C] in
theorem Setup.all (a : b.Setup) : Quota.attached [b.center] b.tree := by
  intro S t c e m
  rcases List.mem_append.mp m with k|k
  · exact a.attached S t (fun e q => c e (List.mem_append_left _ q)) _ k
  · obtain ⟨v,h,rfl⟩ := List.mem_map.mp k
    exact ⟨t _ (.head _),a.bridge S t c v (List.mem_append_right _ h)⟩

omit [DecidableEq C] in
theorem Setup.tree_price (a : b.Setup) {m : Rat} (n : 0≤m) :
    sumOn b.tree (fare (pullMetric b.f.d b.project m n))=b.P*m := by
  have eq : sumOn (mapGraph b.project (Comparison.star b.center b.shadows)) (fare b.f.d)=0 := by
    rw [mapGraph,Comparison.star,sum_map,sum_map]
    apply Eq.trans _ (all_zero b.shadows)
    apply sumOn_congr;intro v h
    have x := (List.mem_filter.mp h).2
    have p : b.project v=b.center := ite_eq_right (by grind)
    change b.f.d.d (b.project b.center) (b.project v)=0
    rw [p,a.solid a.root,b.f.d.diag]
  rw [tree,sum_append,cost_map,cost_map,eq,identity_edges (xs:=b.terms) (g:=b.spine) (ρ:=b.project) (fun _ h => a.solid h) a.geometry.edges.2.1,
    Rat.zero_mul,Rat.add_zero]
  rfl

omit [DecidableEq C] in
theorem posP (b : Region C V) : 0≤b.P := nn_sum (fun _ _ => b.f.d.pos ..)

omit [DecidableEq C] in
theorem Setup.inside_tree (a : b.Setup) {e : Edge V} (m : e∈b.spine) :
    b.area e.1=true ∧ b.area e.2=true := by
  have k := a.geometry.edges.2.1 e m
  exact ⟨a.terms k.1,a.terms k.2⟩
end Offline2087.Blocks.Region
