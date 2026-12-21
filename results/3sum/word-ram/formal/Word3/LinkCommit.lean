import Word3.LinkTrial
import Word3.LinkPass

/-! One correction pass including the actual two-table setup. The
verification program receives exactly the generated returns. It is
charged even if its validation flag is false. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram Trie
open scoped Classical

variable {α G T H A J I Y : Type} {k d j : ℕ}
  [Fintype G] [DecidableEq G] [Fintype T] [Fintype H] [Fintype A] [Fintype J]
  [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
  [Fintype I] [DecidableEq I] [AddCommGroup Y] [DecidableEq Y]
  (b : Block G T H (A × J) A k) (ids : I → Fin b.batches)
  (R : Shifts.Rows I (ell p d) k) (g : Name p d) (t : I → Tag k)
  (L : Lanes α (Direct p d) (Hi I H A) (Band I T J) Y)
  (τ : Origin d)
  [DecidableEq α]
  (r : Codec (Direct p d × Phys.Inter I G))
  (l : Codec (Entry (Direct p d) (Hi I H A) (Band I T J) Y))
  (fa fb : α → ℤ)

open Phys

variable {dev : Device} {U V : Spec} {m : Store} {M z f : ℕ}
    {req : ℕ → Request α g} {rhs : ℕ → α}
    {left : ℕ → Ticket α (FreeStrings b.design R g t) g}
    {S : Array (Point α p d I H A)} {P : Store → Prop}
    {w : Kernel} {cost : Charges} {check : Code} {fee δ : ℕ}

local notation "adapt" => Phys.adapter p b ids R g t

def Validation (M N O : ℕ)
    (req : ℕ → Request α g) (rhs : ℕ → α) (left : ℕ → Ticket α (FreeStrings b.design R g t) g)
    (P : Store → Prop) (dev : Device) (f : ℕ) (S : Array (Point α p d I H A))
    (check : Code) (fee δ : ℕ) : Prop :=
    ∀ i < M, ∀ j < N, ∀ e < O, ((req i,rhs j),left e) ∈ returned b ids R g t L τ →
      Extract P dev f S check fee i j e δ (verify b ids R g t L τ ((req i,rhs j),left e))
        (out b ids R g t L τ ((req i,rhs j),left e)) (fa (left e).1) (fb (rhs j))

omit [Fintype T] in
theorem correct_run (h : Prepared L adapt τ g r l U V M req rhs left P dev f w cost)
    (cells : FitsArray dev S) (hg : disjoint f U V S)
    (hp : Stays f S P)
    (valid : Validation b ids R g t L τ fa fb M U.N V.N req rhs left P dev f S check fee δ)
    (pre : Loaded P U V m) (fit : Fits dev.limit m) (h20 : m 20 = M)
    (v : State (Point α p d I H A)) (held : Held S v m)
    (budget : v.1 + δ * (returned b ids R g t L τ).card ≤ dev.limit) :
    Achieves dev (w.correct check) m
      (cost.correct U V fee (requests L g).card (hits L adapt τ g).card
        (returned b ids R g t L τ).card) fun n =>
      Held S (v.1 + δ * (returned b ids R g t L τ).card,
        onePass b R g L r l fa fb (τ,ids,t) v.2) n ∧
        n 18=0 ∧ Fits dev.limit n ∧ Guard P f U V S m n := by
  apply Prepared.begin_run L adapt τ g r l h pre fit h20
  intro x warm fx h18 _ keep
  have init : Warm (Guard P f U V S m) dev U V x :=
    ⟨⟨warm.context,fun _ hj ht _ => keep _ hj ht⟩,warm.outer,warm.inner⟩
  have stay : Held S v x :=
    ⟨fun i hi => (keep _ (hg i hi).1 (hg i hi).2).trans (held.val i hi),held.mag⟩
  have visit (i : ℕ) (hi : i < M) : req i ∈ requests L g := by
    rw [←mem_toList,←h.order.mem_iff]
    exact List.mem_map.mpr ⟨_,List.mem_range.mpr hi,rfl⟩
  have a := run_pass b ids R g t L τ r l fa fb (h.setup.layout cells hg)
    (Guard.stays hp) h.tab h.ts h.order w.askRight w.askLeft check
    cost.askRight cost.askLeft fee δ
    (fun i hi m hm => h.ask i hi m hm.1)
    (fun i hi j hj hr he m hm => h.pair i hi j hj hr he m hm.1)
    (fun i hi j hj hr he e hE ht hc m hm =>
      valid i hi j hj e hE (mem_filter.mpr
        ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨visit i hi,hr⟩,he⟩,ht⟩,hc⟩) m hm.1)
    v fx init stay h18 budget
  exact a.imp fun _ q => ⟨q.2.1,q.2.2.1,q.2.2.2,q.1.context⟩

end Word3.Probe.Link
