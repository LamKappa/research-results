import Candidate.Offline2087.Calendars
namespace Offline2087.Blocks.Region
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {b : Region C V} {g : Routes C V} {q : Post C V} {u : List Nat}
    {i j : C} {x y : V} {e : Edge V} {B K M N : Nat}

structure Given (b : Region C V) (g : Routes C V) (N M B : Nat) : Prop where
  setup : b.Setup
  grid : Grid b.f N M
  legal : Legal b.f b.area b.p g
  length : g.length≤B

namespace Given
variable (h : b.Given g N M B)
include h

theorem tariff (i : C) :
    let x := (price b.f g i).floor.toNat
    x ≤ B*N ∧ price b.f g i=(x:Rat) := by
  obtain ⟨k,n,z⟩ := exact_sum (paint g i) (fare b.f.d) N
    (fun e _ => h.grid.integral e)
  have upper := Nat.le_trans n (Nat.mul_le_mul_right _
    (Nat.le_trans (paint_size g i) h.length))
  change price b.f g i=(k:Rat) at z
  dsimp only;rw [z,count_cast];exact ⟨upper,rfl⟩

theorem listed : b.vector g ∈ choices (List.range (B*N+1)) M := by
  refine choices_iff.mpr ⟨?_,by rw [vector,List.length_map];exact h.grid.bands⟩
  intro x m;obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  exact List.mem_range.mpr (Nat.lt_succ_of_le (h.tariff i).1)

theorem asleep (t : b.live i=false) : paint g i=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr;intro e m
  have p := h.legal.connected i (fun _ => false) (by
    rw [h.setup.dormant.mp t];intro _ k;contradiction) (fun _ _ => rfl) e m
  exact Bool.noConfusion p.1

theorem exact_at (i : C) : b.weight (b.vector g) i=price b.f g i := by
  by_cases t : b.live i=true
  · have k := List.idxOf_lt_length_of_mem (h.grid.colors i)
    rw [weight,ite_eq_left t,vector,List.getElem?_map,rank,List.getElem?_eq_getElem k,
      List.getElem_idxOf k]
    exact (h.tariff i).2.symm
  · rw [weight,ite_eq_right t,price,h.asleep (by grind)];rfl

theorem whole : b.volume (b.vector g)=Blocks.total b.f g := by
  apply Eq.trans _ (total_eq h.grid.toRegular g)
  exact sumOn_congr _ (fun i _ => h.exact_at i)

theorem clock (i : C) :
    (b.town (b.vector g)).axis.left i=spentBefore b.f g i*b.scale (b.vector g) := by
  let k := b.scale (b.vector g)
  change sumOn (b.f.labels.take (rank b.f i)) (fun j => b.weight (b.vector g) j*k)=_
  rw [sum_scale,early_sum h.setup]
  apply congrArg (· * k)
  have q : sumOn b.f.labels (fun j => if rank b.f j<rank b.f i then b.weight (b.vector g) j else 0)
      +suffix b.f g i=Blocks.total b.f g := by
    rw [←suffix_eq h.grid.toRegular,←total_eq h.grid.toRegular,←sumOn_add]
    apply sumOn_congr;intro j _
    rw [h.exact_at];split <;> grind
  unfold spentBefore;grind

theorem material (i : C) :
    mapGraph b.project (paint g i)=paint g i := by
  apply identity_edges (xs:=b.points)
  · intro x m;exact ite_eq_left ((in_land h.grid.toRegular).mp m)
  intro e m
  exact ⟨(in_land h.grid.toRegular).mpr (h.legal.onroute m).1,
    (in_land h.grid.toRegular).mpr (h.legal.onroute m).2⟩

theorem start {x : V} (u : b.area x=true) :
    ∃ i, b.live i=true ∧ x∈offered (pins b.p) (paint g) i ∧
      rank b.f (b.f.due x)≤rank b.f (b.first x) ∧ rank b.f (b.first x)≤rank b.f i := by
  obtain ⟨i,y,k⟩ := h.legal.served x u
  obtain ⟨v,p⟩ := h.legal.live k
  have ok := real_active (b:=b) p
  exact ⟨i,ok,k,h.setup.due u i ok y⟩

theorem earliest (x : V) :
    ∃ i, b.live i=true ∧ rank b.f (b.first x) ≤ rank b.f i ∧
      x ∈ offered b.marks (paint g) i := by
  by_cases k : b.area x=true
  · obtain ⟨i,p,m,_,w⟩ := h.start k
    refine ⟨i,p,w,?_⟩
    rcases List.mem_append.mp m with m|m
    · exact List.mem_append_left _ (List.mem_append_left _ m)
    · exact List.mem_append_right _ m
  · refine ⟨b.pin.1,real_active h.setup.pivot,?_,?_⟩
    · rw [first,ite_eq_right k];exact Nat.le_refl _
    · apply List.mem_append_left
      rw [marks,ite_eq_left rfl]
      exact List.mem_append_right _ (List.mem_filter.mpr ⟨h.grid.pts _,by grind⟩)

theorem comparison :
    ∃ claim, (b.town (b.vector g)).Model (paint g) claim B := by
  let x := fun v => Classical.choose (h.earliest v)
  have p (v) := Classical.choose_spec (h.earliest v)
  refine ⟨x,?_,?_,fun v => (p v).2.2,fun v => (p v).1,fun v => (p v).2.1,
    fun i => Nat.le_trans (paint_size g i) h.length,?_,?_⟩
  · intro i v m;exact List.mem_append_left _ (h.legal.odd i v m)
  · intro i S c d;exact h.legal.connected i S (fun _ m => c _ (List.mem_append_left _ m)) d
  · intro i
    change sumOn _ (fare (b.normalized (b.vector g))) ≤ b.weight (b.vector g) i*b.scale (b.vector g)
    rw [normalized,cost_map,h.material,h.exact_at];exact Rat.le_refl
  · intro v _
    change b.allowed (x v) v=true
    rw [allowed,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨(p v).1,(p v).2.1⟩

end Given
end Offline2087.Blocks.Region
