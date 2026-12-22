import RP.SF167.PortPost
import RP.SF167.Bids
namespace R67.Port
noncomputable section
open Finset Submodule
open scoped Classical
variable {V E D : Type} [DecidableEq D] [Fintype D] [DecidableEq E] {g : Net V E D}
    {F P : Finset E} {S T B L : Finset (Mask D)} {σ : Mask D} {d : D} {A : Finset D}

def unitName (d : D) : Mask D := fun j => if j=d then 1 else 0
theorem at_name (σ : Mask D) (d : D) : pair σ (unitName d) = σ d := by
  simp [pair,unitName]

def Resolves (A : Finset D) (S : Finset (Mask D)) :=
  ∀ z ∈ rows id S, (∀ d ∈ A, z d = 0) → z=0

omit [Fintype D] in
omit [DecidableEq D] in
theorem Resolves.empty (A : Finset D) : Resolves A ∅ := by
  intro z hz _
  simpa [Submodule.mem_bot] using hz

theorem Resolves.add (h : Resolves A B) (hz : ∀ i ∈ A, σ i = 0)
    (hd : σ d ≠ 0) : Resolves (insert d A) (insert σ B) := by
  intro z hz' h0
  rw [rows_insert] at hz'
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz'
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hx
  change r • σ = x at hr
  subst x
  have hy' : y = 0 := by
    apply h y hy
    intro j hj
    have hh := h0 j (mem_insert_of_mem hj)
    simpa [hz j hj] using hh
  subst y
  rw [add_zero]
  have hh := h0 d (mem_insert_self _ _)
  simp only [add_zero,Pi.smul_apply,smul_eq_mul] at hh
  rw [(mul_eq_zero.mp hh).resolve_right hd,zero_smul]

/-- Eligibility includes an actual fixed coordinate private among all
the optional rows. Base rows may use it too. -/
def Optional (A : Finset D) (a : Mask D → D) (L : Finset (Mask D)) :=
  ∀ i ∈ L, i (a i) ≠ 0 ∧ (∀ d ∈ A, i d = 0) ∧ ∀ j ∈ L, i ≠ j → i (a j) = 0

theorem Resolves.optional (h : Resolves A B) {a : Mask D → D}
    (hp : Optional A a L) (hs : S ⊆ L) :
    Resolves (A ∪ S.image a) (B ∪ S) := by
  induction S using Finset.induction_on with
  | empty => simpa using h
  | @insert i S hi ih =>
    have hs' := (subset_insert _ _).trans hs
    obtain ⟨h1,h2,h3⟩ := hp _ (hs (mem_insert_self _ _))
    rw [image_insert,union_insert,union_insert]
    apply (ih hs').add _ h1
    intro d hd
    rcases mem_union.mp hd with h|h
    · exact h2 _ h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    exact h3 j (hs' hj) (fun he => hi (he.symm ▸ hj))

def onNames (F : Finset E) (A : Finset D) (B : Finset (Mask D)) : Bid E D :=
  ⟨F,A.image unitName,B⟩

theorem named (hw : g.walk (P ∪ F) (g.ask d).1 (g.ask d).2) :
    g.realizes P F (unitName d) := by
  obtain ⟨y,hy⟩ := g.walk_routes (P:=P) (F:=F) hw
  exact ⟨y,fun l hl => (at_name _ _).trans (hy l hl)⟩

theorem Resolves.material (h : Resolves A B)
    (hw : ∀ d ∈ A, g.walk (P ∪ F) (g.ask d).1 (g.ask d).2) :
    Bid.certified g P (onNames F A B) := by
  constructor
  · intro b hb
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hb
    exact named (hw d hd)
  · intro σ hs he
    apply h σ hs
    intro d hd
    have he' := congrFun he ⟨unitName d,mem_image_of_mem unitName hd⟩
    exact (at_name _ _).symm.trans he'

theorem on_attachments {a : Mask D → D} (base : Resolves A B) (hp : Optional A a L)
    (hs : S ⊆ L) (h1 : ∀ d ∈ A, g.walk (P ∪ F) (g.ask d).1 (g.ask d).2)
    (h2 : ∀ i ∈ S, Known g a (P ∪ F) i) :
    Bid.certified g P (onNames F (A ∪ S.image a) (B ∪ S)) := by
  apply (base.optional hp hs).material
  intro d hd
  rcases mem_union.mp hd with h|h
  · exact h1 _ h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact h2 i hi

end
end R67.Port
