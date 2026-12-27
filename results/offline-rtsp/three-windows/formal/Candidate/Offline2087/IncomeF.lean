import Candidate.Offline2087.Peak
import Candidate.Offline2087.Triangle

namespace Offline2087.Follow
open OnlineRTSP OnlineRTSP.Network Channel Offer Quota Island

open Tail (a z)
section Slots
variable {V : Type} {f : Offer.Flow V}
def slotPrice (w : Edge V → Rat) (i : ArcId V) :=
  2*w i.2.1 * max 0 (i.1.clock-a)

theorem triangle {l : List Slot} (k : Offer.covers 0 l) :
    2*sumOn l (fun s => max 0 (s.clock-a)*s.amount)≤z*z := by
  have aux {x : Rat} {l : List Slot} (p : Offer.covers x l) :
      Color.System.sky a x + 2*sumOn l (fun s => max 0 (s.clock-a)*s.amount)≤
        Color.System.sky a 1 := by
    induction l generalizing x with
    | nil => change x=1 at p;rw [p];change _+2*0≤_;grind
    | cons s l ih =>
      obtain ⟨rfl,u,q⟩ := p
      have t := ih q
      have h := Color.System.sky_increment (s:=a) (x:=s.clock) u
      change _+2*(max 0 (s.clock-a)*s.amount+sumOn l
        (fun s => max 0 (s.clock-a)*s.amount))≤_
      grind
  have t := aux k
  have x : Color.System.sky a 0=0 := by decide +kernel
  have y : Color.System.sky a 1=z*z := by decide +kernel
  rw [x,y,Rat.zero_add] at t;exact t

theorem sum_slots (h : f.Data) :
    sumOn f.names (fun i => (f.X i.1 i.2.1/2)*slotPrice f.w i) ≤ z*z := by
  apply Rat.le_trans _ (triangle h.windows)
  rw [Offer.Flow.names,sum_flat,←sum_left]
  apply sumOn_mono
  intro s m
  have b := Rat.mul_le_mul_of_nonneg_left (h.budget s m) (show 0≤max 0 (s.clock-a) by grind)
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left b (by decide))
  rw [sum_flat,pay,←sum_left,←sum_left]
  apply sumOn_mono
  intro e _
  simp only [ids,slotPrice,sumOn,List.foldr_cons,List.foldr_nil];grind

variable [DecidableEq V]
theorem tabulate (f : Offer.Flow V) {u : Tape V}
    (valid : f.names.Nodup) (nd : u.Nodup) (sub : u⊆f.names) (w : ArcId V → Rat) :
    sumOn u w=sumOn f.names (fun i => if decide (i∈u) then w i else 0) := by
  have p : u.Perm (f.names.filter (fun x => decide (x∈u))) := by
    apply (List.perm_ext_iff_of_nodup nd (valid.filter _)).mpr;intro i
    simp only [List.mem_filter,decide_eq_true_eq]
    exact ⟨fun a => ⟨sub a,a⟩,And.right⟩
  rw [sum_perm p,Join.sum_mask]
  rfl
end Slots

variable {C V : Type} [DecidableEq C] [DecidableEq V] {b : Town C V}
    {q : Color.Fraction C V} {t : Circle.Cell} {u : Tape V} {i j : ArcId V}
    {x y : V} {r : Entry V} {K : Nat}

theorem price_le (h : b.Ready) (k : (stage b q t).Routed u) (m : i ∈ u) :
    excess b u i ≤ slotPrice (fare b.d) i := by
  have x := bound h k m
  have w : fare b.d (orient i)=fare b.d i.2.1 := by
    unfold orient;split
    · exact b.d.symm ..
    · rfl
  rw [excess,w,slotPrice]
  exact Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.mul_nonneg (by decide) (b.d.pos ..))

theorem expectation (h : b.Ready) (k : b.sys.Valid q) (big : 36/25<b.extent q)
    {p : 0<(b.data q).h}
    (v : (b.data q).Table (b.rotation q) b.d p
      (choices (h.timed k).toGood (b.rotation q) (b.extent q)) (candidate (b.data q))) :
    let μ := ((b.data q).phases (b.rotation q) p).combine
      (choices (h.timed k).toGood (b.rotation q) (b.extent q))
    μ.avg (fun x => penalty b x.2.1) ≤ Tail.z*Tail.z := by
  intro μ
  have _bound := big
  let f := b.data q
  let cost := slotPrice f.w
  let use := fun x : Entry V => fun i => decide (i ∈ x.2.1)
  have u := f.names_clean v.clean.1 v.clean.2
  have bound : μ.avg (fun x => penalty b x.2.1) ≤
      μ.avg (fun x => sumOn f.names (fun i => if use x i then cost i else 0)) := by
    apply μ.mono
    intro x n
    obtain ⟨nd,s,_⟩ := v.arcs x n
    have row : x.2∈(stage b q x.1).all := ((Mix.combine_mem ..).mp n).2
    have g := turned (h.timed k).toGood (b.rotation q) (b.extent q) x.1
    have d := ((g.campaign (pre:=[]) (l:=(b.L q).slots) rfl).rows _ row).1
    have eq := tabulate f (u:=x.2.1) u nd s cost
    refine Rat.le_trans (b:=sumOn x.2.1 cost) ?_ ?_
    · exact sumOn_mono _ (fun _ m => price_le h d m)
    · rw [eq];exact Rat.le_refl
  apply Rat.le_trans bound
  rw [Mix.events]
  apply Rat.le_trans _ (sum_slots v.data)
  apply sumOn_mono;intro i m
  have cp : 0≤cost i := Rat.mul_nonneg (Rat.mul_nonneg (by decide)
    (show 0≤f.w i.2.1 from b.d.pos ..)) (by grind)
  apply Rat.mul_le_mul_of_nonneg_right _ cp
  rw [Mix.combine_prob]
  refine Rat.le_trans (b:=((b.data q).phases (b.rotation q) p).avg
    (fun _ => f.X i.1 i.2.1/2)) ?_ ?_
  · exact Mix.mono _ (fun t n => v.edge i m t n)
  · rw [Mix.const];exact Rat.le_refl
end Offline2087.Follow
