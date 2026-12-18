import RP.Tempo.TreeCode

namespace Tempo.Bin
open Cell
variable {I J : Type} {x y z : I → Cell}

theorem rent (h : Small s (scale x)) (g : Small s (scale y)) :
    Small s (fun i => fee (x i) (y i)) := by
  have a := ((Small.const _ 2).mul h).add (Small.const _ 1)
  have b := ((Small.const _ 2).mul g).add (Small.const _ 1)
  simpa only [scale,fee,length] using (a.add b).add (Small.const _ 1)

theorem packed (h : Small s (scale x)) (g : Small s (scale y)) :
    Small s (scale (fun i => node (x i) (y i))) :=
  ((Small.const _ 1).add h).add g

namespace Good
theorem post (h : Good x y) (he : ∀ i,y i=z i) : Good x z := by
  rw [← funext he]
  exact h

theorem pull (h : Good x y) (a : J → I) :
    Good (fun i => x (a i)) (fun i => y (a i)) := by
  obtain ⟨c,he,hc⟩ := h
  exact ⟨c,fun _ => he _,hc.pull _⟩

theorem join (h : Good x y) (g : Good y z) : Good x z := by
  have hy := h.bound
  have hz := hy.trans g.bound
  obtain ⟨a,ha,h1⟩ := h
  obtain ⟨b,hb,h2⟩ := g
  refine ⟨.seq a b,?_,?_⟩
  · intro i; simp only [Code.run,tick,ha,hb]
  refine ((h1.add (hy.trans h2)).add (rent (Small.refl _) hz)).mono ?_
  intro i
  simp only [Code.run,tick,ha,hb,le_refl]

theorem link (h : Good x y) (g : Good x z) : Good x (fun i => node (y i) (z i)) := by
  have hy := packed h.bound g.bound
  obtain ⟨a,ha,h1⟩ := h
  obtain ⟨b,hb,h2⟩ := g
  refine ⟨.both a b,?_,?_⟩
  · intro i; simp only [Code.run,tick,ha,hb]
  refine ((h1.add h2).add (rent (Small.refl _) hy)).mono ?_
  intro i
  simp only [Code.run,tick,ha,hb,le_refl]

theorem self (x : I → Cell) : Good x x :=
  ⟨.arg, fun _ => rfl, (rent (Small.refl (scale x)) (Small.refl _)).mono
    (fun _ => (Nat.zero_add _).le)⟩

theorem fixed (x : I → Cell) (v : Cell) : Good x (fun _ => v) :=
  ⟨.const v, fun _ => rfl, (rent (y:=fun _ => v) (Small.refl (scale x)) (Small.const _ _)).mono
    (fun _ => (Nat.zero_add _).le)⟩

theorem left (h : Good x (fun i => node (y i) (z i))) : Good x y := by
  apply h.join
  let w := fun i => node (y i) (z i)
  have hs : Small (scale w) (scale y) :=
    (Small.refl _).mono fun i => by simp only [scale,w,size];omega
  exact ⟨.left,fun _ => rfl,(rent (Small.refl _) hs).mono fun _ => (Nat.zero_add _).le⟩

theorem right (h : Good x (fun i => node (y i) (z i))) : Good x z := by
  apply h.join
  let w := fun i => node (y i) (z i)
  have hs : Small (scale w) (scale z) :=
    (Small.refl _).mono fun i => by simp only [scale,w,size];omega
  exact ⟨.right,fun _ => rfl,(rent (Small.refl _) hs).mono fun _ => (Nat.zero_add _).le⟩

theorem branch {p : I → Prop} (h : Good x y) (he : ∀ i,(y i).yes=true ↔ p i)
    (hy : Good (fun i : Subtype p => x i) (fun i => z i))
    (hn : Good (fun i : Subtype (fun i => ¬p i) => x i) (fun i => z i)) :
    Good x z := by
  have hs : Small (scale x) (scale z) := Small.extend (p:=p) hy.bound hn.bound
  obtain ⟨t,ht,ct⟩ := h
  obtain ⟨a,ha,ca⟩ := hy
  obtain ⟨b,hb,cb⟩ := hn
  have hc : Small (scale x) (fun i => if (y i).yes then (a.run (x i)).2 else (b.run (x i)).2) := by
    apply Small.extend (p:=p)
    · exact ca.mono fun i => by simp only [ite_eq_left ((he i).mpr i.property),le_refl]
    exact cb.mono fun i => by simp only [ite_eq_right (mt (he i).mp i.property),le_refl]
  refine ⟨.branch t a b,?_,?_⟩
  · intro i
    by_cases hp : p i
    · simp only [Code.run,tick,ht,ite_eq_left ((he i).mpr hp)]
      exact ha ⟨i,hp⟩
    simp only [Code.run,tick,ht,ite_eq_right (mt (he i).mp hp)]
    exact hb ⟨i,hp⟩
  refine ((ct.add hc).add (rent (Small.refl _) hs)).mono ?_
  intro i
  by_cases hp : p i
  · have ht' : (a.run (x i)).1=z i := ha ⟨i,hp⟩
    simp only [Code.run,tick,ht,ite_eq_left ((he i).mpr hp),ht',le_refl]
  have ht' : (b.run (x i)).1=z i := hb ⟨i,hp⟩
  simp only [Code.run,tick,ht,ite_eq_right (mt (he i).mp hp),ht',le_refl]

end Good
end Tempo.Bin
