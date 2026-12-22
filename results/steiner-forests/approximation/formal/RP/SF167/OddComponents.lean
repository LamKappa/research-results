import RP.SF167.RealQuote
/-! A binary support test with no auxiliary edge in the returned set.
Root every connected component and route the two ends of each name
to the root. The root terms cancel exactly on the orthogonal space. -/
namespace R67.Lift
open Finset Submodule Module
open scoped Classical
noncomputable section
variable {V E D : Type} [DecidableEq E] [Fintype D] [Fintype V] [DecidableEq V]
    {g : Net V E D} {P Q : Finset E}

omit [Fintype D] [DecidableEq V] in
theorem root_each (g : Net V E D) (S : Finset E) :
    ∃ f : V → V, (∀ x, g.walk S x (f x)) ∧
      ∀ e ∈ S, f (g.ends e).1 = f (g.ends e).2 := by
  have ne (x) : (g.block S x).Nonempty := ⟨_,g.block_self _ _⟩
  let r := fun B : Finset V => if h : B.Nonempty then some h.choose else none
  let f := fun x => (r (g.block S x)).getD x
  have hf (x : V) : r (g.block S x) = some (f x) := by
    simp [f,r,ne]
  refine ⟨f,fun x => ?_,?_⟩
  · apply g.walk_symm
    apply g.in_block.mp
    simpa only [f,r,dite_eq_left (ne x),Option.getD_some] using (ne x).choose_spec
  intro e he
  exact Option.some.inj ((hf _).symm.trans ((congrArg r (g.block_eq.mpr (g.walk_edge he))).trans
    (hf _)))

omit [DecidableEq V] in
theorem exact_parity {m : Mask D}
    (hp : ∀ l, g.closed P l → g.closed Q l → pair (g.sig l) m=0) : g.realizes P Q m := by
  obtain ⟨f,hf,he⟩ := root_each g (P ∪ Q)
  choose r hr using fun x => g.walk_routes (P:=P) (F:=Q) (hf x)
  let u := fun (e : E) (d : D) => r (g.ask d).1 e-r (g.ask d).2 e
  refine ⟨fun e => pair (u e) m,?_⟩
  intro l hl
  let L := l ∘ f
  have hc : g.closed (P ∪ Q) L := fun e hh => congrArg l (he _ hh)
  have h₀ := hp L (g.closed_union.mp hc).1 (g.closed_union.mp hc).2
  have hs (d : D) : g.sig l d - g.sig L d = ∑ e ∈ Q, g.jump l e * u e d := by
    simp only [Net.sig,L,Function.comp_apply,u,mul_sub,sum_sub_distrib,← hr _ _ hl]
    abel
  calc
    _ = pair (g.sig l - g.sig L) m := by
      rw [show pair (g.sig l-g.sig L) m = pair (g.sig l) m-pair (g.sig L) m by
        simp only [pair,Pi.sub_apply,sub_mul,sum_sub_distrib],h₀,sub_zero]
    _ = _ := by
      simp only [pair,Pi.sub_apply,hs,sum_mul,mul_sum,mul_assoc]
      rw [sum_comm]

def hidden (g : Net V E D) (P Q : Finset E) : Submodule Bit (Mask D) where
  carrier := {m | ∃ l, g.closed P l ∧ g.closed Q l ∧ g.sig l=m}
  zero_mem' := ⟨0,fun _ _ => rfl,fun _ _ => rfl,by funext d;simp [Net.sig]⟩
  add_mem' := by
    rintro x y ⟨l,hl,hq,rfl⟩ ⟨u,hu,hv,rfl⟩
    refine ⟨l+u,fun e he => ?_, fun e he => ?_, ?_⟩
    · simp only [Pi.add_apply,hl _ he,hu _ he]
    · simp only [Pi.add_apply,hq _ he,hv _ he]
    funext d
    simp only [Net.sig,Pi.add_apply]
    ring
  smul_mem' := by
    rintro c x ⟨l,hl,hq,rfl⟩
    refine ⟨c • l,fun e he => ?_,fun e he => ?_,?_⟩
    · simp only [Pi.smul_apply,hl _ he]
    · simp only [Pi.smul_apply,hq _ he]
    funext d
    simp only [Net.sig,Pi.smul_apply,smul_sub]

variable [DecidableEq D]
omit [DecidableEq V] in
theorem certificate {S : Finset (Mask D)} (hh : detects g P Q (rows id S)) :
    ∃ b : Bid E D, b.buy=Q ∧ b.claim=S ∧ b.masks.card ≤ dim (rows id S) ∧
       Bid.certified g P b := by
  let U := hidden g P Q
  have hl : faithful U.mkQ (rows id S) := by
    intro x hx he
    rw [mkQ_apply,Submodule.Quotient.mk_eq_zero] at he
    obtain ⟨l,hp,hq,rfl⟩ := he
    exact hh _ hp hq hx
  obtain ⟨f,hf,hz⟩ := Guard.finite_image hl
  let B := univ.image (Guard.columns f)
  let b : Bid E D := ⟨Q,B,S⟩
  refine ⟨b,rfl,rfl,card_image_le.trans_eq (Fintype.card_fin _),?_,?_⟩
  · intro x h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    apply exact_parity
    intro l hp hq
    have he : U.mkQ (g.sig l) = 0 := by
      rw [mkQ_apply,Submodule.Quotient.mk_eq_zero]
      exact ⟨l,hp,hq,rfl⟩
    rw [Guard.column_pair,hz _ he]
    rfl
  intro x hx he
  apply hf _ hx
  funext i
  rw [←Guard.column_pair]
  exact congrFun he ⟨Guard.columns f i,mem_image_of_mem _ (mem_univ i)⟩

end
end R67.Lift
