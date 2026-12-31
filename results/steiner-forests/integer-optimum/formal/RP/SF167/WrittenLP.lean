import RP.SF167.CellTree
namespace R67.Matrix
noncomputable section
open Finset
open scoped Classical
variable {V E D X Y : Type} [DecidableEq D] [QCode V] [QCode E] [QCode D]

open Form
variable [Fintype E] [DecidableEq E] [Fintype V] [DecidableEq V] [Fintype D]
    (g : Net V E D) {P : Finset E} {z : Values E D} {es : List E} {n : ℕ}
    {a : Front E D} {M : Market E D} {f : D → E → ℚ} {x : E → ℚ}

variable (a : Front E D) (es : List E)


def root (E D : Type) [Fintype E] [QCode E] : Rows (Id E D) :=
  each univ (fun i => [⟨var (.original i),constant 1⟩,⟨var (.edge i),var (.original i)⟩])

structure Problem (E D : Type) where
  minimize : Form (Id E D)
  rows : Rows (Id E D)

def build : Problem E D := ⟨total g Id.original, root E D ++ subtree g a es depth g.free⟩
def ValuesOf (M : Problem E D) := {c | ∃ z, holds M.rows z ∧ M.minimize.eval z = c}

omit [DecidableEq E] [Fintype D] in
omit [DecidableEq D] [QCode D] in
theorem root_eq :
    holds (root E D) z ↔ (∀ e, original z e ≤ 1) ∧ ∀ e, edges z e ≤ original z e := by
  rw [root,every]
  simp [holds,original,edges,forall_and]

omit [DecidableEq D] in
theorem spec (x : E → ℚ) :
    LP.projection a g es x ↔ ∃ z, original z=x ∧ holds (build g a es).rows z := by
  constructor
  · rintro ⟨h1,y,h2,h3⟩
    obtain ⟨z,h4,h5,h6⟩ := complete g a es _ _ _ x h3
    refine ⟨z,h4,(both _ _ _).mpr ⟨root_eq.mpr ?_,h6⟩⟩
    rw [h4,h5];exact ⟨h1,h2⟩
  rintro ⟨z,rfl,hz⟩
  obtain ⟨hr,h1⟩ := (both (root E D) _ _).mp hz
  obtain ⟨h2,h3⟩ := root_eq.mp hr
  exact ⟨h2,_,h3,sound g a es _ _ z h1⟩

omit [DecidableEq D] in
theorem written : ValuesOf (build g a es)=LP.costs a g es := by
  ext c
  constructor
  · rintro ⟨z,hz,hc⟩
    exact ⟨original z,(spec _ _ _ _).mpr ⟨z,rfl,hz⟩,(total_eq g _ _).symm.trans hc⟩
  rintro ⟨x,hx,he⟩
  obtain ⟨z,rfl,hz⟩ := (spec _ _ _ _).mp hx
  exact ⟨z,hz,(total_eq g _ _).trans he⟩

def system := build g (Orders.row g (Orders.order E)) (Orders.order E)

theorem written_eq : ValuesOf (system g) = Orders.lp g := written _ _ _

theorem lifts_all {H : Finset E} (hh : g.serves H) :
    ∃ z, original z=Net.paidBits H ∧ holds (system g).rows z := by
  apply (spec _ _ _ _).mp
  exact LP.all_integers (Orders.listed E)
    (Orders.valid (g.possible_iff.mpr ⟨H,hh⟩) (Orders.listed E)) hh

theorem delivered (hg : g.possible) :
    ∃ H, Orders.output g=some H ∧ g.serves H ∧ g.forest H ∧
      g.opt ∅ ∈ ValuesOf (system g) ∧ g.opt ∅ ≤ g.bill H ∧
      ∀ c ∈ ValuesOf (system g), g.bill H ≤ (33567/20000)*c := by
  rw [written_eq];exact Orders.same _ hg

end
end R67.Matrix
