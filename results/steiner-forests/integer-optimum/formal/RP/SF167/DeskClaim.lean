import RP.SF167.ForcePin
import RP.SF167.BandRun
namespace R67.Net.Band
noncomputable section
open Finset
open scoped Classical
open Collection ForestDP
variable {V E D : Type} [QCode V] [QCode E] [DecidableEq V] [DecidableEq E] [Fintype V]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p q : V → ℚ} {k m n : ℕ}
namespace Desk

structure Claim (V E : Type) where
  items : Finset E
  names : Finset V

variable {h f : Claim V E}

def debit (g : Net V E D) (p : V → ℚ) (h : Claim V E) := net p h.names (g.bill h.items)

structure Valid (g : Net V E D) (N : Finset E) (p : V → ℚ) (L : Finset V)
    (x : V) (X : Finset V) (a : ℚ) (h : Claim V E) : Prop where
  sub : h.items ⊆ N
  small : h.names ⊆ L
  links : ∀ v ∈ X ∪ h.names, g.walk h.items x v
  cost : debit g p h ≤ a

structure Ready (g : Net V E D) (N : Finset E) (p : V → ℚ) (L : Finset V)
    (x y : V) (a : ℚ) (h : Claim V E)  : Prop extends Valid g N p L x {x,y} a h where
  forest : g.forest h.items
  quiet : ¬Hit g h.items p

def trimmed (g : Net V E D) (h : Claim V E) : Claim V E :=
  ⟨(keepForest g.ends univ.serial h.items.serial).toFinset,h.names⟩

theorem trimming (g : Net V E D) (h : Claim V E) :
    (trimmed g h).items ⊆ h.items ∧ g.forest (trimmed g h).items ∧
    ∀ x y, g.walk h.items x y → g.walk (trimmed g h).items x y := by
  have ht := keepForest_ok (g:=g) (vs:=univ.serial) (by simp) h.items.serial
  rwa [serial_toFinset] at ht

theorem Valid.trim (hh : Valid g N p L x X a h) :
    Valid g N p L x X a (trimmed g h) := by
  obtain ⟨hs,_,ht⟩ := trimming g h
  exact ⟨hs.trans hh.sub,hh.small,fun v hv => ht _ _ (hh.links _ hv),
    (sub_le_sub (g.bill_mono hs) le_rfl).trans hh.cost⟩

omit [Fintype V] in
omit [QCode V] [QCode E] in
theorem Valid.packed (hh : Valid g N p L x X a h) : Packed g N p L x X a :=
  ⟨h.names,hh.small,g.bill h.items,⟨h.items,hh.sub,le_rfl,hh.links⟩,hh.cost⟩

omit [Fintype V] in
omit [QCode V] [QCode E] in
theorem Valid.weaken {Y : Finset V} (hh : Valid g N p L x X a h) (hs : Y ⊆ X) (hl : L ⊆ H) (ha : a ≤ b) :
    Valid g N p H x Y b h :=
  ⟨hh.sub,hh.small.trans hl,fun v hv =>
    hh.links v (union_subset_union hs (Subset.refl _) hv),hh.cost.trans ha⟩

omit [Fintype V] in
omit [QCode V] [QCode E] in
theorem Ready.floor (hp : ∀ v, 0 ≤ p v) (hh : Ready g N p L x y a h) :
    -peak p L ≤ a := by
  have hm : Valid g h.items p L x {x,y} a h :=
    ⟨Subset.refl _,hh.small,hh.links,hh.cost⟩
  exact (hm.packed.inspect hp).resolve_left hh.quiet

def nil (V E : Type) : Claim V E := ⟨∅,∅⟩

omit [Fintype V] in
omit [QCode V] [QCode E] in
theorem nil_ok (g : Net V E D) (N : Finset E) (p : V → ℚ) (L : Finset V) (x : V) :
    Valid g N p L x {x} 0 (nil V E) := by
  refine ⟨empty_subset _,empty_subset _,?_,?_⟩
  · intro v hv
    have he : v=x := by simpa [nil] using hv
    rw [he];exact g.walk_self _ _
  simp [nil,debit,net,value,g.bill_empty]
end Desk
end
end R67.Net.Band
