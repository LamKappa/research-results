import RP.SF167.Registers
namespace R67.Parcel
open Finset Port
noncomputable section
open scoped Classical
variable {V E D : Type} [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  [DecidableEq E] {g : Net V E D} {P F : Finset E} {h : History E}
  {A : Finset D} {H S T B L : Finset (Mask D)} {i j : Mask D} {d : D}
  {f : Mask D → Pouch D} {n t : ℕ} {u v : Prices D} {r : ℚ}

/-- The large sheets are a convenient, possibly redundant list source.
An actual order here promises only its own rows. -/
abbrev sourceRights (g : Net V E D) (P : Finset E) (h : History E) := Badge.wanted g P h periods
abbrev rights (g : Net V E D) (P : Finset E) (h : History E) := Badge.wanted g P h 0

omit [DecidableEq D] in
theorem plain (i : Mask D) : rights g P h i = {i} := by
  unfold rights Badge.wanted
  split
  next he =>
    have h₀ : (Badge.lower g P h 0 i).card = 0 := Nat.eq_zero_of_le_zero he.2
    rw [card_eq_zero.mp h₀]
    rfl
  rfl

omit [DecidableEq D] in
theorem plain_set (H : Finset (Mask D)) : H.biUnion (rights g P h) = H := by
  ext i
  simp only [mem_biUnion,plain,mem_singleton]
  exact ⟨fun ⟨_,h,e⟩ => e.symm ▸ h,fun h => ⟨_,h,rfl⟩⟩

structure ListOf (D : Type) where
  enabled : Finset (Mask D)
  packet : Mask D → Pouch D

variable {b : ListOf D}

def clearBase (A : Finset D) (S : Finset (Mask D)) :=
  S.filter fun i => ∀ d ∈ A,i d=0

def ready (b : ListOf D) (A : Finset D) (B : Finset (Mask D)) : Probe D :=
  ⟨A,B,clearBase A b.enabled⟩

structure Law (g : Net V E D) (P : Finset E) (h : History E) (b : ListOf D) : Prop where
  listed : b.enabled ⊆ g.labels P h
  all : ∀ S ⊆ b.enabled,Resolves (Pouch.collected b.packet S) (S.biUnion (rights g P h))
  marks : ∀ i ∈ b.enabled,∀ k,i (b.packet i k) ≠ 0

structure Valid (g : Net V E D) (P : Finset E) (h : History E) (b : ListOf D) (q : Probe D) :
    Prop where
  law : Law g P h b
  base : q.base ⊆ g.labels P h
  secured : Resolves q.root (q.base.biUnion (rights g P h))
  extra : q.pool=clearBase q.root b.enabled

variable {q : Probe D}
theorem Valid.fresh (hv : Valid g P h b q) (hi : i ∈ q.pool) :
    i ∈ b.enabled ∧ ∀ d ∈ q.root,i d=0 :=
  mem_filter.mp (show i ∈ clearBase q.root b.enabled from hv.extra ▸ hi)

theorem Valid.listed (hv : Valid g P h b q) : q.pool ⊆ g.labels P h :=
  fun _ hi => hv.law.listed (hv.fresh hi).1

theorem Valid.separate (hv : Valid g P h b q) (hh : g.Progress P g.cost h) :
    Disjoint q.base q.pool := by
  apply disjoint_left.mpr
  intro j hj h'
  apply Net.label_ne hh (hv.base hj)
  exact hv.secured _ (row_mem id (mem_biUnion.mpr
    ⟨j,hj,Badge.wanted_main _⟩)) (hv.fresh h').2

theorem Valid.resolves (hv : Valid g P h b q) (hs : S ⊆ q.pool) (hq : Bool) :
    Resolves (fixed q hq ∪ Pouch.collected b.packet S)
      ((stack q hq ∪ S).biUnion (rights g P h)) := by
  have hp := hv.law.all S (fun i hi => (hv.fresh (hs hi)).1)
  cases hq
  · simpa [fixed,stack] using hp
  simp only [fixed,stack,ite_true,union_biUnion]
  apply Badge.protects hv.secured hp
  intro j hj d hd
  obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
  exact (Badge.extension g P h 0).support i j hj d ((hv.fresh (hs hi)).2 d hd)

theorem Valid.actual {z : Stock E D} (hv : Valid g P h b q)
    (hz : Gainful (prepaid g P) b.packet u q z) :
    let x := columnOf P b.packet q z
    x.claim ⊆ g.labels P h ∧ Bid.Auth g P (rights g P h) x ∧
    p*g.bill x.buy < ∑ i ∈ x.claim,u i := by
  have hst : stack q z.main ⊆ g.labels P h := by
    unfold stack
    split
    · exact hv.base
    exact empty_subset _
  refine ⟨union_subset hst (hz.subset.trans hv.listed),?_,?_⟩
  · apply Bid.true_mark (hv.resolves hz.subset z.main)
    intro d hd
    rw [show P ∪ (z.buys \ P)=P ∪ z.buys by ext; simp]
    apply g.lift_walk _ subset_union_right
    rcases mem_union.mp hd with he|he
    · exact hz.main _ he
    obtain ⟨i,hi,j,rfl⟩ := Pouch.enters.mp he
    exact hz.extra i hi j
  have h₀ := hz.cheap
  rw [after_price] at h₀
  exact h₀
end
end R67.Parcel
