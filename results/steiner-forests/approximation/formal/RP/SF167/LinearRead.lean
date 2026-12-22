import RP.SF167.FourSeats
namespace R67.Readout
open Finset Port
open scoped Classical
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D] {i j h : Mask D}
    {R : Finset D} {A : Finset (Mask D)} {f : Mask D → D}

omit [DecidableEq D] in
theorem additive (i m t : Mask D) : pair i (m+t) = pair i m+pair i t := by
  simp only [pair,Pi.add_apply,mul_add,sum_add_distrib]

theorem scaled (i : Mask D) (d : D) (k : Bit) :
    pair i (k • unitName d) = k*i d := by
  rw [←at_name i d]
  simp only [pair,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm k]

omit [DecidableEq D] in
theorem several {I : Type} (i : Mask D) (J : Finset I) (z : I → Mask D) :
    pair i (∑ j ∈ J,z j) = ∑ j ∈ J,pair i (z j) := by
  simp only [pair,Finset.sum_apply,mul_sum]
  exact sum_comm

def patch (A : Finset (Mask D)) (f : Mask D → D) (u : Mask D) :=
  u + ∑ j ∈ A,(1-pair j u) • unitName (f j)

theorem programmed (hi : i ∈ A) (hn : i (f i) ≠ 0)
    (sep : ∀ j ∈ A, j≠i → i (f j)=0) (u : Mask D) :
    pair i (patch A f u)=1 := by
  rw [patch,additive,several,sum_eq_single_of_mem _ hi]
  · rw [scaled,(bit_cases _).resolve_left hn,mul_one]
    abel
  intro j hj he
  rw [scaled,sep j hj he,mul_zero]

theorem last_only (hh : h ∈ A)
    (hn : ∀ j ∈ A, j≠h → i (f j)=0) (u : Mask D) :
    pair i (patch A f u) = pair i u + (1-pair h u)*i (f h) := by
  rw [patch,additive,several,sum_eq_single_of_mem _ hh,scaled]
  intro j hj he
  rw [scaled,hn j hj he,mul_zero]

def choose (R : Finset D) (A : Finset (Mask D)) (f : Mask D → D) (b u : Mask D) :=
  patch A f (b+Guard.clip R u)

omit [Fintype D] in
theorem clipped_unit {d : D} (hd : d ∈ R) :
    Guard.clip R (unitName d) = unitName d := by
  funext j
  by_cases hj : j=d
  · subst j;simp [Guard.clip,hd]
  simp [Guard.clip,unitName,hj]

theorem change (hi : ∀ j ∈ A,j≠h → i (f j)=0) (hh : h ∈ A)
    {d : D} (hd : d ∈ R) (b u : Mask D) :
    pair i (choose R A f b (u+unitName d)) =
      pair i (choose R A f b u)+(i d-h d*i (f h)) := by
  rw [choose,choose,map_add,clipped_unit hd,←add_assoc,last_only hh hi,last_only hh hi,
    additive _ _ (unitName _), additive h _ (unitName _),at_name,at_name]
  ring

theorem unbiased (hi : ∀ j ∈ A,j≠h → i (f j)=0) (hh : h ∈ A)
    (he : ∃ d ∈ R,i d ≠ h d * i (f h)) (b : Mask D) :
    (fair D).avg (fun u => oddVal i (choose R A f b u)) = 1/2 := by
  obtain ⟨d,hd,hd'⟩ := he
  let e := Equiv.addRight (unitName d)
  let g := fun u => oddVal i (choose R A f b u)
  have ha : (fair D).avg g = (fair D).avg (fun u => g (e u)) :=
    Fintype.sum_equiv e.symm _ _ (fun u => by simp [fair,Mass.uniform])
  have hb : ∀ u,g u + g (e u)=1 := by
    intro u
    change oneBit _ + oneBit (pair i (choose R A f b (u+unitName d)))=1
    rw [change hi hh hd,(bit_cases _).resolve_left (sub_ne_zero.mpr hd')]
    exact bit_unit _
  have hc : (fair D).avg (fun u => g u+g (e u))=1 := by
    simp only [hb]; exact Mass.const ..
  rw [Mass.add] at hc
  change (fair D).avg g = _
  linarith only [ha,hc]

end
end R67.Readout
