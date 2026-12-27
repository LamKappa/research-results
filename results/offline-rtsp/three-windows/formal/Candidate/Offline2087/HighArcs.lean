import Candidate.Offline2087.SecondMain

namespace Offline2087.Follow
open OnlineRTSP OnlineRTSP.Network Channel Offer Quota Island

variable {C V : Type} [DecidableEq C] [DecidableEq V] {b : Town C V}
    {q : Color.Fraction C V} {t : Circle.Cell} {u : Tape V} {i j : ArcId V}
    {x y : V} {r : Entry V} {K : Nat}


theorem through {V : Type} [DecidableEq V] {u : Tape V} {x y : V}
    (k : below (u.map orient) y x=true) (P : V → Prop) (p : P y)
    (walk : ∀ i∈u, below (u.map orient) (orient i).2 x=true → P (orient i).1 → P (orient i).2) :
    P x := by
  classical
  let S := fun v => decide (below (u.map orient) v x=true → P v)
  have live : S y=true := decide_eq_true (fun _ => p)
  have go : Split.closed S (u.map orient) := by
    intro e m d
    obtain ⟨i,r,rfl⟩ := List.mem_map.mp m
    apply decide_eq_true
    intro v
    have a : below (u.map orient) (orient i).1 x=true := by
      apply lower_closure (fun _ m => m) _ v
      exact going (g:=u.map orient) (x:=(orient i).1) (y:=(orient i).2) (List.mem_map.mpr ⟨i,r,rfl⟩) _ (here ..)
    exact walk i r v ((of_decide_eq_true d) a)
  have z : S x=true := close_down _ live go k
  exact (of_decide_eq_true z) (here ..)

attribute [local irreducible] pick
section Selected
variable (h : b.Ready) (v : b.sys.Valid q) (big : 36/25<b.extent q)
include h v big

theorem routed :
    (stage b q (record b q).1.1).Routed (forest b q) := by
  let t := (record b q).1.1
  have w : (stage b q t).Good := turned (h.timed v).toGood _ _ _
  exact ((w.campaign (pre:=[]) (l:=(b.L q).slots) rfl).rows _ (phase h v big).2.2).1

theorem late_label (m : i∈forest b q)
    (t : Tail.a < peak b (forest b q) (orient i).2) {j : Nat} (a : j<3) :
    j<i.1.tag := by
  have r := routed h v big
  have z := bound h r m
  by_cases u : i.1.tag≤j
  · have eq := Pieces_time ((h.timed v).bands _ (r.details m).1) a u
    have := (window_range a).2
    have y : Tail.d<Tail.a := by decide +kernel
    grind
  · omega

theorem high_start (m : i∈forest b q)
    (t : Tail.a<peak b (forest b q) (orient i).2) :
    3≤(panel (b.data q) (forest b q)).start i := by
  let u := forest b q
  let f := b.data q
  let x := origin b u (orient i).2
  let k := (panel f u).start i
  by_cases v₀ : k<3
  · have run : (stage b q (record b q).1.1).Routed u := routed h v big
    have charge : Tail.a<b.release x := t
    have p : 0<height f u (orient i).2 k :=
      ready_at (L:=stage b q (record b q).1.1) ((h.timed v).windows big)
        h.full rfl run m (Nat.le_refl _) (late_label h v big m t v₀)
    have r : below (u.map orient) (orient i).2 x=true := reaches ..
    have c : below (late u k) (orient i).2 x=true := by
      apply through r (fun y => below (late u k) (orient i).2 y=true) (here ..)
      intro e g y a
      have t : Tail.a<peak b u (orient e).2 := by have := under h y;grind
      have w : orient e∈late u k := late_mem.mpr ⟨e,g,late_label h v big g t v₀,rfl⟩
      exact going (x:=(orient e).1) (y:=(orient e).2) w _ a
    have y := (window_range v₀).2
    have da : Tail.d<Tail.a := by decide +kernel
    have z : 0<Price.values ((b.L q).rights x) k := positiveBelow (f:=f) h.full p c
    rw [early_forbidden (h.timed v) (h.clocks q x) v₀ (by grind)] at z
    grind
  · change 3≤k;omega

set_option maxHeartbeats 600000 in
theorem retained (m : i∈forest b q)
    (t : Tail.a<peak b (forest b q) (orient i).2) :
    orient i ∈ kept b q := by
  let u := (record b q).1
  let f := b.data q
  let z := f.assign (candidate f u)
  let o := f.offsets (b.rotation q) u
  let w := (record b q).2.1
  have k : 3≤z.start i := high_start h v big m t
  have r : z.retain f.vs b.d f.r o w i=true := by
    cases e : z.retain f.vs b.d f.r o w i with
    | true => rfl
    | false => rw [z.deleted] at e;grind
  change orient i∈(forest b q |>.filter (z.retain f.vs b.d f.r o w) |>.map orient)
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨m,r⟩,rfl⟩

theorem high_main (t : Tail.a<b.release x) : main b q x=true := by
  by_cases k : main b q x=true
  · exact k
  · have p : off b q x=true := by simp [off,k]
    have d := linking h v big
    obtain ⟨j,a,z⟩ := d x p
    have s : b.release x ≤ b.axis.left j := h.axis.mono z
    have := early h p a
    grind

attribute [local irreducible] forest main
theorem in_component (m : i∈forest b q)
    (t : Tail.a<peak b (forest b q) (orient i).2) :
    main b q (orient i).1=true ∧ main b q (orient i).2=true := by
  let u := forest b q
  let x := origin b u (orient i).2
  have a : Tail.a<b.release x := t
  have r : below (u.map orient) (orient i).2 x=true := reaches ..
  have eq (i) (g : i∈u) (v₀ : Tail.a<peak b u (orient i).2) :
      main b q (orient i).1=main b q (orient i).2 :=
    flags b q _ (List.mem_append_left _ (List.mem_append_left _ (retained h v big g v₀)))
  have high := high_main h v big a
  have right : main b q (orient i).2=true := by
    by_cases p : main b q (orient i).2=true
    · exact p
    have z := through r (fun y => main b q y≠true) p (by
      intro e g y k
      rw [←eq e g (by have := under h y;grind)]
      exact k)
    contradiction
  exact ⟨(eq _ m t).trans right,right⟩
end Selected
end Offline2087.Follow
