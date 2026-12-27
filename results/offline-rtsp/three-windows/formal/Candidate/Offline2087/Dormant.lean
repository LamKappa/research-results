import Candidate.Offline2087.Rank

/-! If both prunings refuse all dormant leaves, their union also
refuses them. In the split case two exceptional leaves consume the
single-tree rank slack. -/
namespace Offline2087.Quota
open OnlineRTSP OnlineRTSP.Network Payment
variable {V : Type} {vs : List V} {o : V} {C : Side V} {g b G : Graph V}

theorem degree_nn (g : Graph V) (S : Side V) : 0 ≤ degree g S := by
  apply nn_sum;intro e _;exact bit_nn _

theorem degree_mono (nd : g.Nodup) (h : g ⊆ b) (C : Side V) : degree g C ≤ degree b C :=
  sum_subset nd h (fun _ _ => bit_nn _)

theorem degree_integral (g : Graph V) (S : Side V) :
    degree g S=(((g.filter (crosses S)).length:Nat):Rat) := by
  have eq := sumOn_constant (g.filter (crosses S)) 1
  rw [Rat.mul_one,Join.sum_mask] at eq
  exact eq

theorem degree_two {g : Graph V} {C : Side V} (a : 1 ≤ degree g C) (k : degree g C ≠ 1) :
    2 ≤ degree g C := by
  rw [degree_integral] at a k ⊢
  have t : (g.filter (crosses C)).length ≠ 1 := by
    intro e;rw [e,Rat.natCast_ofNat] at k;contradiction
  have u : (1:Nat) ≤ (g.filter (crosses C)).length := by
    apply Rat.natCast_le_natCast.mp;rw [Rat.natCast_ofNat];exact a
  have l := Rat.natCast_le_natCast.mpr (show 2 ≤ (g.filter (crosses C)).length by omega)
  rw [Rat.natCast_ofNat] at l;exact l

theorem one_edge (h : attached [o] g) (away : C o=false)
    {v : V} (m : v ∈ vertices g) (c : C v=true) : 1 ≤ degree g C := by
  by_cases cross : ∃ e ∈ g, crosses C e=true
  · obtain ⟨e,k,z⟩ := cross
    have t := member_le (f:=fun a => if crosses C a then (1:Rat) else 0)
      (fun _ _ => bit_nn _) k
    rw [ite_eq_left z] at t
    exact t
  · have co : ConstantOn (fun x => !(C x)) g := by
      intro e k
      have t := fun q => cross ⟨e,k,q⟩
      unfold crosses at t;grind
    have z := constant_of_attached h (fun _ k => by
      obtain rfl := List.mem_singleton.mp k;rw [away];rfl) co v m
    rw [c] at z;contradiction

variable [DecidableEq V]

theorem live_iff (vs : List V) (o : V) (g : Graph V) (C : Side V) :
    inside vs C (absent o g)=false ↔ ∃ v ∈ vs, C v=true ∧ v ∈ o::vertices g := by
  rw [show ∀ b : Bool, b=false ↔ ¬b=true by intro b;cases b <;> decide,inside_iff]
  simp only [absent,decide_eq_true_eq]
  grind

theorem degree_low (h : attached [o] g) (away : C o=false)
    (vs : List V) : live vs (absent o g) C ≤ degree g C := by
  unfold live
  split
  · exact degree_nn g C
  · next k =>
    obtain ⟨v,_,c,d⟩ := (live_iff ..).mp (by grind : inside vs C (absent o g)=false)
    rcases List.mem_cons.mp d with rfl|m
    · grind
    · exact one_edge h away m c

theorem stable_low (h : attached [o] g) (away : C o=false)
    (stable : degree g C ≠ 1) (vs : List V) : 2*live vs (absent o g) C ≤ degree g C := by
  have b := degree_low h away vs
  unfold live at *
  split at b
  · have := degree_nn g C;grind
  · have := degree_two b stable;grind

theorem union_stable (u : attached [o] g) (v : attached [o] b)
    (ng : g.Nodup) (nb : b.Nodup)
    (away : C o=false) (p : degree g C ≠ 1) (q : degree b C ≠ 1)
    (vs : List V) : 2*live vs (absent o (extend g b)) C ≤ degree (extend g b) C := by
  have one := stable_low u away p vs
  have two := stable_low v away q vs
  have g₁ : g ⊆ extend g b := fun _ m => List.mem_append_left _ m
  have b₁ : b ⊆ extend g b := by
    intro e m
    by_cases t : e ∈ g
    · exact List.mem_append_left _ t
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨m,decide_eq_true t⟩)
  have hi := Rat.le_trans one (degree_mono ng g₁ C)
  have hj := Rat.le_trans two (degree_mono nb b₁ C)
  rw [absence_union]
  unfold live at *
  have := inside_meet vs C (absent o g) (absent o b)
  grind

/-- A positive growth interval. A quotient of a single tree has q=1
and can tolerate two exceptional leaves. A quotient with one additional
edge has q=0 and all dormant leaves must have been pruned. -/
theorem layer {awake sleeping loose : List (Side V)} {q : Rat}
    (home : o ∈ vs) (cover : partition vs (awake++sleeping++loose))
    (big : Local vs G) (thin : g ⊆ G) (nd : g.Nodup)
    (rank : ∀ C ∈ awake++sleeping++loose, PackedRank vs G C)
    (sparse : Sparse vs G q) (touch : attached [o] g)
    (stable : ∀ C ∈ sleeping, 2*live vs (absent o g) C ≤ degree g C)
    (away : ∀ C ∈ loose, C o=false) (leaves : (loose.length:Rat) ≤ 2*q) :
    sumOn awake (degree g) ≤ 2*sumOn awake (live vs (absent o g)) := by
  have a := sumOn_mono sleeping stable
  rw [sum_left] at a
  have b := sumOn_mono loose (fun C m => degree_low touch (away C m) vs)
  have lim : sumOn loose (live vs (absent o g)) ≤ (loose.length:Rat) := by
    have c (C : Side V) : live vs (absent o g) C ≤ 1 := by unfold live;split <;> grind
    have t := sumOn_mono loose (fun C _ => c C)
    rwa [sumOn_constant,Rat.mul_one] at t
  have visit (e) (k : e ∈ g) : absent o g e.1=false ∧ absent o g e.2=false := by
    have x := (endpoints g e k).1
    have y := (endpoints g e k).2
    simp [absent,x,y]
  have t := quotient_degree cover big thin nd rank visit ⟨o,home,by simp [absent]⟩ sparse
  simp only [sum_append] at t
  grind

end Offline2087.Quota
