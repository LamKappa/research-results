import Candidate.Offline2087.ParityPort
namespace Offline2087.Blocks.Region
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {b : Region C V} {g : Routes C V} {q : Post C V} {u : List Nat}
    {i j : C} {x y : V} {e : Edge V} {B K M N : Nat}

omit [DecidableEq C] in
theorem Setup.common (a : b.Setup) (v : x∈b.terms) (z : y∈b.terms) :
    Island.Linked b.spine x y := by
  intro S c
  cases eq : S b.center with
  | true =>
    have k := a.connect S (fun _ m => by rw [List.mem_singleton.mp m];exact eq) c
    exact (k _ v).trans (k _ z).symm
  | false =>
    have k := a.connect (fun i => !(S i))
      (fun _ m => by rw [List.mem_singleton.mp m,eq];rfl)
      (fun e n => by dsimp only;rw [c e n])
    have u := k x v;have w := k y z;grind

theorem Setup.carried (a : b.Setup) (t : b.live i=true) :
    Quota.attached (pins b.p i) b.spine := by
  obtain ⟨v,z⟩ := a.real t
  intro S p c
  have u := a.common a.root (a.mem.mpr (.inr (real_port z))) S c
  have k : S b.center=true := u.trans (p _ z)
  exact a.attached _ (fun _ m => by rw [List.mem_singleton.mp m];exact k) c

variable (b q)
def attach (i : C) :=
  if b.live i then Ports.pad b.f.vs b.spine (pins q i) else []
def finish (w : Paint C V) :=
  combine b.f.labels (Paint.append (b.attach q) w)
def GoodMore (w : Paint C V) :=
  (∀ i, Packed (pins b.p i) (w i)) ∧ (∀ i, b.live i=false → w i=[]) ∧
    (∀ i, ∀ u∈w i, b.area u.1=true ∧ b.area u.2=true) ∧
    ∀ x, b.area x=true → ∃ i, rank b.f (b.f.due x)≤rank b.f i ∧
      x∈Island.offered (pins b.p) w i

variable {b q}
namespace Given
variable (h : b.Given g N M B)
include h

theorem padded (i : C) :
    let z := b.attach (target b.f g) i
    (∀ x, odd x z=odd x (paint g i)) ∧ sumOn z (fare b.f.d) ≤ 2*b.P ∧
    (∀ e, e∈z ↔ b.live i=true ∧ e∈b.spine) := by
  have cover : Covers (pins (target b.f g) i) [b.center] b.spine := by
    intro S u c y t
    rw [target_eq h.grid.toRegular] at t
    have k := h.legal.odd _ _ (List.mem_filter.mp t).2
    exact h.setup.connect _ u c y (h.setup.mem.mpr (.inr (real_port k)))
  obtain ⟨a,bill,m⟩ := Ports.valid (tree:=b.spine) h.grid.pts h.grid.nd h.setup.geometry.edges.1 cover
    (target_even h.grid.toRegular _ _) b.f.d
  by_cases t : b.live i=true
  · simp only [attach,ite_true,true_and,t]
    refine ⟨?_,bill,m⟩
    intro x
    rw [←odd_at,a,target_flip h.grid.toRegular,odd_at]
  · have q : b.live i=false := by grind
    have u := h.asleep q
    rw [u]
    dsimp only
    rw [attach,ite_eq_right t]
    refine ⟨fun _ => rfl,?_,fun _ => by simp [q]⟩
    change (0:Rat)≤_
    have := b.posP;grind

theorem fits {w : Paint C V} (r : b.GoodMore w) :
    Fits b.f b.area b.p g (b.finish (target b.f g) w) := by
  let z := b.attach (target b.f g)
  have paint_eq : paint (b.finish (target b.f g) w)=Paint.append z w :=
    paint_combine h.grid.toRegular _
  have odd_eq (i) (x) : odd x (paint (b.finish (target b.f g) w) i)=odd x (paint g i) := by
    rw [paint_eq,Paint.append,odd_join,(r.1 i).even,Bool.xor_false]
    exact (h.padded i).1 x
  have sub (i : C) (k : b.live i=true) : b.spine⊆z i :=
    fun e n => ((h.padded i).2.2 e).mpr ⟨k,n⟩
  refine ⟨⟨h.legal.posts,?_,?_,?_,fun i v m => h.legal.odd i v ((odd_eq _ _).symm.trans m)⟩,odd_eq,?_⟩
  · intro e m
    have a : e.2 ∈ Paint.append z w e.1 := seen m
    rcases List.mem_append.mp a with p|p
    · exact h.setup.inside_tree (((h.padded _).2.2 _).mp p).2
    · exact r.2.2.1 _ _ p
  · intro x m;rw [Serves,paint_eq]
    obtain ⟨i,y,c⟩ := r.2.2.2 x m
    refine ⟨i,y,?_⟩
    rcases List.mem_append.mp c with p|p
    · exact List.mem_append_left _ p
    · exact List.mem_append_right _ (vertices_monotone (List.subset_append_right ..) p)
  · intro i;rw [paint_eq]
    intro S p c e m
    rcases List.mem_append.mp m with v|v
    · obtain ⟨t,k⟩ := ((h.padded _).2.2 e).mp v
      exact h.setup.carried t _ p (fun _ m => c _ (List.mem_append_left _ (sub i t m))) e k
    · exact (r.1 i).attached _ p (fun _ m => c _ (List.mem_append_right _ m)) _ v
  · intro i x p y q _
    rw [paint_eq]
    have a := h.setup.common (h.setup.mem.mpr (.inr (real_port p)))
      (h.setup.mem.mpr (.inr (real_port q)))
    exact a.more (fun _ m => List.mem_append_left _ (sub i (real_active p) m))

end Given
end Offline2087.Blocks.Region
