import RP.SF167.Columns

/-! A sparse obstruction to a system of additive binary edge labels.
All demand labels come from actual cuts closed on the paid prefix. -/
namespace R67.Lift
noncomputable section
open Finset Submodule Module
open scoped Classical

variable {V E D I : Type} [DecidableEq E] [Fintype I]
    (g : Net V E D) (P Q : Finset E) (σ : I → Mask D)

def detects (U : Submodule Bit (Mask D)) : Prop :=
  ∀ l, g.closed P l → g.closed Q l → g.sig l ∈ U → g.sig l=0

omit [DecidableEq E] in
theorem certified_detects [Fintype D] {b : Bid E D} (hc : Bid.certified g P b) :
    detects g P b.buy (rows id b.claim) := by
  intro l hp hq hu
  apply hc.2 _ hu
  funext j
  exact g.mask_orthogonal (hc.1 _ j.property) hp hq

def col (σ : I → Mask D) (d : D) : Mask I := fun i => σ i d
def balanced (φ : V → Mask I) :=
  (∀ e ∈ P, φ (g.ends e).1 = φ (g.ends e).2) ∧
    ∀ d, φ (g.ask d).1 - φ (g.ask d).2 = col σ d

def consistent (φ : V → Mask I) :=
  balanced g P σ φ ∧ ∀ e ∈ Q, φ (g.ends e).1 = φ (g.ends e).2

def boundary (e : E) :=
  ∀ l, g.closed P l → g.closed Q l → g.sig l=0 → g.jump l e=0

def gap (g : Net V E D) (φ : V → Mask I) (e : E) :=
  φ (g.ends e).1 - φ (g.ends e).2

variable {g P Q σ} {φ : V → Mask I}
omit [Fintype I] in
omit [DecidableEq E] in
theorem constant (h : ∀ i, ∃ f, g.closed P f ∧ g.sig f=σ i) :
    ∃ φ, balanced g P σ φ := by
  choose f hf using h
  refine ⟨fun x i => f i x,?_ ,?_⟩
  · intro e he
    funext i
    exact (hf i).1 e he
  intro d
  funext i
  exact congrFun (hf i).2 d

omit [Fintype I] in
theorem extensible (hc : consistent g P Q σ φ) (e : E) (he : ¬ boundary g P Q e) :
    ∃ ψ, consistent g P (insert e Q) σ ψ := by
  unfold boundary at he
  push Not at he
  obtain ⟨l,hp,hq,hσ,ht⟩ := he
  let ψ := fun x => φ x - l x • gap g φ e
  have hx {x y : V} (h : l x=l y) : ψ x - ψ y = φ x - φ y := by
    unfold ψ; rw [h,sub_sub_sub_cancel_right]
  refine ⟨ψ,⟨?_,?_⟩,?_⟩
  · intro i hi
    exact sub_eq_zero.mp ((hx (hp i hi)).trans (sub_eq_zero.mpr (hc.1.1 _ hi)))
  · intro d
    exact (hx (sub_eq_zero.mp (congrFun hσ d))).trans (hc.1.2 d)
  intro i hi
  rcases mem_insert.mp hi with rfl|h
  · have h₁ : l (g.ends i).1-l (g.ends i).2 = 1 := (bit_cases _).resolve_left ht
    apply sub_eq_zero.mp
    unfold ψ
    rw [sub_sub_sub_comm, ← sub_smul,h₁,one_smul]
    exact sub_self _
  exact sub_eq_zero.mp ((hx (hq i h)).trans (sub_eq_zero.mpr (hc.2 i h)))

omit [Fintype I] in
theorem maximal (Q : Finset E) (h : ∃ φ, balanced g P σ φ) :
    ∃ A ⊆ Q, (∃ φ, consistent g P A σ φ) ∧ ∀ e ∈ Q, boundary g P A e := by
  obtain ⟨φ,hφ⟩ := h
  let S := Q.powerset.filter (fun A => ∃ ψ, consistent g P A σ ψ)
  have he : S.Nonempty := ⟨∅,mem_filter.mpr
    ⟨mem_powerset.mpr (empty_subset _),φ,hφ,by simp⟩⟩
  obtain ⟨A,ha,hm⟩ := S.exists_max_image Finset.card he
  obtain ⟨hs,ψ,hψ⟩ := mem_filter.mp ha
  have hh := mem_powerset.mp hs
  refine ⟨_,hh,⟨_,hψ⟩,?_⟩
  intro e hq
  by_cases he : e ∈ A
  · exact fun l _ hc _ => sub_eq_zero.mpr (hc e he)
  by_contra hb
  have hi : insert e A ∈ S := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hq hh),extensible hψ _ hb⟩
  have := hm _ hi
  rw [card_insert_of_notMem he] at this
  omega

def generates (σ : I → Mask D) (L : Finset (Mask I)) :=
  ∀ w : Mask I, (∀ x ∈ L, pair x w=0) → ∀ d, pair (col σ d) w=0

theorem representing {m : Mask D} (hm : m ∈ rows σ univ) :
    ∃ w : Mask I, ∀ d, pair (col σ d) w = m d := by
  obtain ⟨w,hw⟩ := mem_rows_iff.mp hm
  refine ⟨w,fun d => ?_⟩
  rw [← hw,sum_apply]
  exact sum_congr rfl fun i _ => mul_comm ..

theorem select {A : Finset E} (_ha : A ⊆ Q)
    (hc : consistent g P A σ φ) (hd : detects g P Q (rows σ univ)) :
    ∃ B ⊆ Q \ A, B.card ≤ Fintype.card I ∧ generates σ (B.image (gap g φ)) := by
  obtain ⟨B,hB,he,hspan⟩ := row_basis (gap g φ) (Q \ A)
  refine ⟨B,hB,?_,?_⟩
  · rw [he]
    exact (Submodule.finrank_le ..).trans_eq (Module.finrank_pi ..)
  intro w hw
  let L := Net.evalRows (fun _ : Unit => w)
  have hn : rows (gap g φ) (Q \ A) ≤ L.ker := by
    rw [hspan]
    apply rows_le.mpr
    intro i hi
    rw [LinearMap.mem_ker]
    exact funext fun _ => hw _ (mem_image_of_mem _ hi)
  let l := fun x => L (φ x) ()
  have eq (x y : V) : l x-l y = L (φ x-φ y) () := by rw [map_sub];rfl
  have hp : g.closed P l := fun i hi => by unfold l; rw [hc.1.1 _ hi]
  have hq : g.closed Q l := by
    intro e he
    by_cases he' : e ∈ A
    · unfold l;rw [hc.2 _ he']
    have hi : L (gap g φ e)=0 := hn (row_mem _ (mem_sdiff.mpr ⟨he,he'⟩))
    exact sub_eq_zero.mp ((eq _ _).trans (congrFun hi ()))
  have hs (d : D) : g.sig l d=pair (col σ d) w := by
    rw [Net.sig,eq,hc.1.2];rfl
  have hmem : g.sig l ∈ rows σ univ := by
    rw [mem_rows_iff]
    refine ⟨w,?_⟩
    funext d
    rw [sum_apply,hs]
    exact sum_congr rfl fun i _ => mul_comm ..
  intro d
  exact (hs d).symm.trans (congrFun (hd l hp hq hmem) d)

end
end R67.Lift
