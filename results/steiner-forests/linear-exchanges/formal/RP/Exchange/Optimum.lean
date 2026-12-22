import RP.Exchange.Separation
namespace Exchange
open Finset
open scoped Classical
noncomputable section
variable {d b n : ℕ}
variable (m : ℕ) (R : Finset (Old d b n)) (A : Finset (Leaf d b n))
    (i : Arm d b)
namespace Diagram
variable (g : Diagram d b n)

theorem arm_lower (hm : 4 ≤ m) (hd : 2 ≤ d) (hf : Required g R A) :
    refund m R i + (n+2)*(m+1) ≤ unitArm m n + (localLeaves A i).card*(m+1) := by
  have hu := g.special_count R A i hd hf
  have ho := g.two_sides R A i hd hf
  have hd' := Nat.mul_le_mul_left m (g.all_charged R A i hd hf)
  have he := refund_eq m R i hm
  unfold count at he
  have hx := kept_count R i
  have h0 := new_count A i
  have hq : 1 ≤ (saved R i).card + lastCut R i := by
    by_cases h : sp i (Fin.last n) ∈ R
    · simp [lastCut,h]
    have h' : 0 < (saved R i).card := card_pos.mpr
      ⟨Fin.last n,mem_filter.mpr ⟨mem_univ _,h⟩⟩
    omega
  unfold unitArm
  nlinarith only [hd',he,h0,hu,ho,hq,Nat.mul_le_mul_right (saved R i).card hm,
    congrArg (m*·) hx]

theorem optimal (hm : 4 ≤ m) (hd : 2 ≤ d) (hf : Required g R A) :
    fee m univ (univ : Finset (Leaf d b n)) ≤ fee m R A := by
  have hl := sum_le_sum (s:=univ) (fun i _ => g.arm_lower m R A i hm hd hf)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,arm_size,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,← sum_mul,sum_local] at hl
  have hc := charges m R A hm
  rw [price_F]
  unfold before at hc
  unfold unitArm at hl
  nlinarith only [hl,hc]

theorem minimal (hd : 2 ≤ d) (hf : Required g R ∅) : R = ∅ := by
  have ht : tags R univ = ∅ := by rw [g.no_marooned R ∅ hd hf];simp [tags,active]
  apply eq_empty_of_forall_notMem
  rintro ⟨j,p|z⟩ he
  · have hl : 0 < missingStem R j := by
      cases p using Fin.lastCases with
      | last => simp [missingStem,lastCut,sp] at he ⊢;simp [he]
      | cast p =>
        have h := card_pos.mpr (show (ordinary R j).Nonempty from
          ⟨p,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
        unfold missingStem
        omega
    have hp := hl.trans_le (stem_bound R j)
    have hu := sum_pieces R (univ : Finset (Leaf d b n))
    rw [ht,card_empty] at hu
    exact hp.ne' ((single_le_sum (f:=fun k => (pieces R univ k).card)
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq hu |>.antisymm (Nat.zero_le _))
  exact notMem_empty _ (g.active_sub ∅ (g.disconnected_paid R ∅ hd hf (x:=(j,z)) he))

theorem old_serves : Required g ∅ ∅ := by
  rintro _ _ ⟨x,y,rfl,rfl,_⟩
  exact g.old_all x y

theorem all_connected (hd : 0 < d) (x : Vertex d b n) : g.route ∅ univ x root := by
  rcases x with (_|⟨i,j|t⟩)|G
  · exact .refl
  · exact g.spine_root (fun _ => notMem_empty _) j
  · exact g.arm_root (fun _ => notMem_empty _) t
  · let v := g.contact G ⟨0,hd⟩
    have h := g.reverse (g.add_step (R:=∅) (mem_univ v))
    have he : g.supplier v = G := g.supply ..
    rw [he] at h
    exact Research.PhysicalGraph.Reach.trans _ h (g.arm_root (fun _ => notMem_empty _) v.2)

theorem old_connected (e : Old d b n) : g.route ∅ ∅ (node e) root := by
  rcases e with ⟨i,j|t⟩
  · exact g.spine_root (fun _ => notMem_empty _) j
  · exact g.arm_root (fun _ => notMem_empty _) t

theorem old_acyclic (hd : 2 ≤ d) (e : Old d b n) :
    ¬ g.route {e} ∅ (node e) (parent e) := by
  intro hc
  have aux : ∀ v w, g.route ∅ ∅ v w → g.route {e} ∅ v w := by
    intro v w hw
    induction hw with
    | refl => exact .refl
    | @snoc a b _ h ih =>
      obtain ⟨p,hp,he⟩ := h
      cases p with
      | inr x => simp at hp
      | inl u =>
        by_cases h : u = e
        · subst u
          change (node e,parent e) = (a,b) ∨ (node e,parent e) = (b,a) at he
          apply Research.PhysicalGraph.Reach.trans _ ih
          rcases he with h|h <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
          · exact hc
          exact g.reverse hc
        exact ih.snoc ⟨_,kept_old.mpr (by simpa using h),he⟩
  have hf : Required g {e} ∅ := by
    rintro _ _ ⟨x,y,rfl,rfl,_⟩
    exact aux _ _ (g.old_all x y)
  simpa using g.minimal {e} hd hf

theorem star_acyclic (x : Leaf d b n) :
    ¬ g.route univ (univ.erase x) (terminal x) (center (g.supplier x)) := by
  intro h
  let c := fun u : Vertex d b n => u = terminal x
  have hh : ∀ y ∈ (univ.erase x), c (terminal y) = c (center (g.supplier y)) := by
    intro y hy
    have hn := (mem_erase.mp hy).1
    simp [c,terminal,node,leafId,center]
    exact fun h h' => hn (Prod.ext h h')
  have hu := g.invariant (R:=univ) (fun e he => (he (mem_univ e)).elim) hh h
  simp [c,center,terminal,node] at hu

end Diagram
end
end Exchange
