import RP.SF165.Stop.Columns
import RP.SF167.GraphTasks

/-! Deterministic public head of each declared old class, with exactly
one key at its full original price. The adjusted peak can occur elsewhere. -/

namespace R65.Stop
noncomputable section
open Finset R67 R67.Net
open scoped Classical

variable {V E D : Type} [Fintype V] [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F H Z : Finset E} {L B M S U : Finset V} {x y : V}
    {p q : V → ℚ} {a b σ : ℚ}

namespace Lead
variable [QCode V]

def group (g : Net V E D) (Z : Finset E) (M : Finset V) (x : V) :=
  M ∩ g.block Z x

def choose (p : V → ℚ) (A : Finset V) (x : V) :=
  ForestDP.argmin (fun i => 0-p i) A.serial (A.serial.head?.getD x)

def leader (g : Net V E D) (Z : Finset E) (M : Finset V) (p : V → ℚ) (x : V) :=
  choose p (group g Z M x) x

def roster (g : Net V E D) (Z : Finset E) (M : Finset V) (p : V → ℚ) :=
  M.image (leader g Z M p)

omit [QCode V] in
theorem self (g : Net V E D) (Z : Finset E) (hx : x ∈ M) :
    x ∈ group g Z M x := mem_inter.mpr ⟨hx,g.block_self _ _⟩

omit [Fintype V] [DecidableEq V] in
theorem choose_eq (p : V → ℚ) (A : Finset V) (ha : A.Nonempty) (x y : V) :
    choose p A x = choose p A y := by
  have h : A.serial ≠ [] := by simpa using ha.ne_empty
  rw [choose,choose,List.head?_eq_some_head h]
  rfl

omit [Fintype V] [DecidableEq V] in
theorem choose_ok (p : V → ℚ) (A : Finset V) (ha : A.Nonempty) (x : V) :
    choose p A x ∈ A ∧ ∀ v ∈ A, p v ≤ p (choose p A x) := by
  have h : A.serial ≠ [] := by simpa using ha.ne_empty
  have hf : A.serial.head?.getD x ∈ A.serial := by
    rw [List.head?_eq_some_head h]
    exact List.head_mem h
  obtain ⟨hm,_,hc⟩ := ForestDP.minimum (fun i => 0-p i) A.serial (A.serial.head?.getD x)
  have hh : ForestDP.argmin (fun i => 0-p i) A.serial (A.serial.head?.getD x) ∈ A.serial :=
    hm.elim (fun he => by rw [he];exact hf) id
  refine ⟨mem_serial.mp hh,?_⟩
  intro v hv
  exact (sub_le_sub_iff_left _).mp (hc v (mem_serial.mpr hv))

theorem leader_ok (g : Net V E D) (Z : Finset E) (p : V → ℚ) (hx : x ∈ M) :
    leader g Z M p x ∈ M ∧ g.walk Z x (leader g Z M p x) ∧
    ∀ y ∈ M, g.walk Z y x → p y ≤ p (leader g Z M p x) := by
  obtain ⟨hy,hb⟩ := choose_ok p (group g Z M x) ⟨x,self g Z hx⟩ x
  obtain ⟨hm,hw⟩ := mem_inter.mp hy
  exact ⟨hm,g.walk_symm (g.in_block.mp hw),fun _ hv hvx =>
    hb _ (mem_inter.mpr ⟨hv,g.in_block.mpr hvx⟩)⟩

theorem leader_eq (hx : x ∈ M) (p : V → ℚ) (hw : g.walk Z x y) :
    leader g Z M p x = leader g Z M p y := by
  have he : group g Z M x = group g Z M y := by rw [group,group,g.block_eq.mpr hw]
  rw [leader,leader,← he]
  exact choose_eq _ _ ⟨_,self g Z hx⟩ _ _

theorem member (g : Net V E D) (Z : Finset E) (p : V → ℚ) (hx : x ∈ M) :
    leader g Z M p x ∈ roster g Z M p := mem_image_of_mem _ hx

theorem sub (g : Net V E D) (Z : Finset E) (M : Finset V) (p : V → ℚ) :
    roster g Z M p ⊆ M := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  exact (leader_ok g Z p hv).1

theorem representative (hx : x ∈ roster g Z M p) : leader g Z M p x = x := by
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  exact (leader_eq hv p (leader_ok g Z p hv).2.1).symm

theorem independent (g : Net V E D) (Z : Finset E) (M : Finset V) (p : V → ℚ) :
    g.independent Z (roster g Z M p) := by
  intro u hu v hv hw
  exact (representative hu).symm.trans ((leader_eq (sub g Z M p hu) p hw).trans
    (representative hv))

theorem highest (hp : ∀ v, 0 ≤ p v) (hx : x ∈ roster g Z M p) :
    peak p (group g Z M x) = p x := by
  have hu := sub g Z M p hx
  have hh := (leader_ok g Z p hu).2.2
  rw [representative hx] at hh
  exact le_antisymm (peak_le (hp x) fun _ hv =>
    hh _ (mem_inter.mp hv).1 (g.in_block.mp (mem_inter.mp hv).2))
    (le_peak _ (self g Z hu))

end Lead

end
end R65.Stop
