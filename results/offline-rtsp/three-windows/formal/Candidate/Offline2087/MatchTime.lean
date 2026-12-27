import Candidate.Offline2087.PhysicalBlocks
namespace Offline2087.Root
open OnlineRTSP OnlineRTSP.Network Blocks Quota Lattice

variable {m n : Nat} {I : Input n} {p : 0<upper I} {xs : Orders I}
    {i j : Color m} {e : Hop (coreN I)}

variable {g h : Road m I} {L : Plan (coreN I)} {l : List (Color m)}

theorem express (w : L.map times=l.map (ticketPair I p h)) :
    paid L=sumOn l (Blocks.price (field m I p) h)*stepSize I := by
  have q := congrArg (fun v => sumOn v Prod.snd) w
  rw [sum_map,sum_map] at q
  rw [←sum_scale];exact q

theorem part {f : Field (Color m) (SiteOf I)} (ok : Regular f) (h : Road m I)
    (l : List (Color m)) (nd : l.Nodup) (i : Color m)
    (early : ∀ v∈l, Blocks.rank f i≤Blocks.rank f v) :
    sumOn l (Blocks.price f h)≤Blocks.suffix f h i := by
  rw [←suffix_eq ok]
  let ν := fun j => if Blocks.rank f i≤Blocks.rank f j then Blocks.price f h j else 0
  have k : sumOn l (Blocks.price f h)=sumOn l ν :=
    sumOn_congr _ (fun v m => (ite_eq_left (early _ m)).symm)
  rw [k]
  apply Quota.sum_subset (w:=ν) nd (fun _ _ => ok.colors _)
  intro v _
  unfold ν;split
  · exact nn_sum (fun _ _ => f.d.pos ..)
  · exact Rat.le_refl

theorem bill_whole (w : L.map times=l.map (ticketPair I p h)) (nd : l.Nodup)
    (d : Attains (field m I p) g h targetGamma) :
    paid L≤targetGamma*(Blocks.total (field m I p) g*stepSize I) := by
  let f := field m I p
  let i : Color m := ⟨0,Nat.succ_pos _⟩
  have b : sumOn l (Blocks.price f h)≤Blocks.suffix f h i :=
    part (normal ..) h l nd i (fun v _ => by
      change rank (field m I p) i ≤ _
      rw [rank_eq];exact Nat.zero_le _)
  have a : Blocks.suffix f h i≤targetGamma*Blocks.total f g-spentBefore f g i := d _
  have z := suffix_le f g i
  unfold spentBefore at a
  rw [express w,←Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.le_trans b (by grind))
    (Rat.le_of_lt (lattice_facts p).2.1)

theorem tail (ok : Regular (field m I p)) (z : l.Pairwise (fun i j => i.val<j.val))
    (w : L.map times=l.map (ticketPair I p h)) {A B : Plan (coreN I)}
    {v : Leg (coreN I)} (e : L=A++v::B) :
    ∃ i∈l, v.atTime=chrono I i ∧ paid (v::B)≤Blocks.suffix (field m I p) h i*stepSize I := by
  rw [e,List.map_append] at w
  obtain ⟨u,r,t,_,a⟩ := List.map_eq_append_iff.mp w.symm
  rw [List.map_cons] at a
  obtain ⟨i,d,rfl,b,k⟩ := List.map_eq_cons_iff.mp a
  rw [t,List.pairwise_append,List.pairwise_cons] at z
  have o : (i::d).Pairwise (fun x y => x.val<y.val) := List.pairwise_cons.mpr z.2.1
  have n : (i::d).Nodup := o.imp (fun h k => by rw [k] at h;omega)
  have under : ∀ x∈i::d, rank (field m I p) i≤rank (field m I p) x := by
    intro x y;rw [rank_eq,rank_eq]
    rcases List.mem_cons.mp y with rfl|m
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (z.2.1.1 x m)
  have y : (v::B).map times = (i::d).map (ticketPair I p h) := by rw [List.map_cons,List.map_cons,b,k]
  refine ⟨i,by rw [t];exact List.mem_append_right _ (.head _),(congrArg Prod.fst b).symm,?_⟩
  rw [express y]
  exact Rat.mul_le_mul_of_nonneg_right (part ok h _ n i under) (Rat.le_of_lt (lattice_facts p).2.1)

theorem realize (a : m+1=1000000)
    (w : L.map times=(used (graph m I xs)).map (ticketPair I p h))
    (p₀ : Offline2087.Joined (core I) none L) (srv : Full (Offline2087.service L))
    (q : Attains (field m I p) (graph m I xs) h targetGamma) : Realization I xs L := by
  refine ⟨srv,p₀,?_,?_⟩
  · rw [←whole p m];exact bill_whole w (unique _) q
  · intro A v B e
    obtain ⟨i,t,o,k⟩ := tail (normal ..) (ordered _) w e
    rw [o]
    refine ⟨active a p _ t,?_⟩
    have y := Rat.mul_le_mul_of_nonneg_right (q i) (Rat.le_of_lt (lattice_facts p).2.1)
    rw [←whole p m,←suffix_price a p]
    unfold spentBefore at y
    grind
end Offline2087.Root
