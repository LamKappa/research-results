import RP.Exchange.Uniform
import Mathlib.Data.Fintype.Sigma

/-! A finite chain for the ports assigned to each vertex. Each original
vertex contributes two distinct ends, even when it has no assigned port. -/
namespace Exchange.Chain
open Finset
open scoped Classical
noncomputable section
variable {V I : Type} [Fintype I] [DecidableEq V] (owner : I → V)
def width (v : V) := Fintype.card {i // owner i = v}
abbrev Point := Σ v : V, Fin (width owner v + 2)
abbrev Link := Σ v : V, Fin (width owner v + 1)
def first (v : V) : Point owner := ⟨v,0⟩
def last (v : V) : Point owner := ⟨v,Fin.last _⟩
def left (a : Link owner) : Point owner := ⟨a.1,a.2.castSucc⟩
def right (a : Link owner) : Point owner := ⟨a.1,a.2.succ⟩
def index (v : V) : {i // owner i = v} ≃ Fin (width owner v) := Fintype.equivFin _
def place (i : I) : Point owner :=
  ⟨owner i,((index owner _ ⟨i,rfl⟩).castSucc).succ⟩
@[simp] theorem at_owner (i : I) : (place owner i).1 = owner i := rfl
theorem in_middle (i : I) :
    0 < (place owner i).2.val ∧ (place owner i).2.val < width owner (owner i)+1 := by
  have := (index owner (owner i) ⟨i,rfl⟩).isLt
  simp only [place, Fin.val_succ,Fin.val_castSucc]
  omega

theorem inject_left : Function.Injective (left owner) := by
  rintro ⟨v,x⟩ ⟨u,y⟩ h
  have e : v=u := congrArg Sigma.fst h
  subst u
  simpa [left] using h
theorem inject_right : Function.Injective (right owner) := by
  rintro ⟨v,x⟩ ⟨u,y⟩ h
  have e : v=u := congrArg Sigma.fst h
  subst u
  simpa [right] using h
theorem inject_first : Function.Injective (first owner) := fun _ _ h => congrArg Sigma.fst h
theorem inject_last : Function.Injective (last owner) := fun _ _ h => congrArg Sigma.fst h

theorem distinct_ends (v u : V) : first owner v ≠ last owner u := by
  intro h
  have hh := congrArg (fun p : Point owner => p.2.val) h
  simp [first,last] at hh
theorem place_first (i : I) (v : V) : place owner i ≠ first owner v := by
  intro h
  have hh := congrArg (fun p : Point owner => p.2.val) h
  simp [first,place] at hh
theorem place_last (i : I) (v : V) : place owner i ≠ last owner v := by
  intro h
  have he : owner i = v := congrArg Sigma.fst h
  have hh := congrArg (fun p : Point owner => p.2.val) h
  have := (in_middle owner i).2
  rw [← he] at hh
  exact this.ne (by simpa only [last,Fin.val_last] using hh)

theorem inject_place : Function.Injective (place owner) := by
  intro i j h
  have he : owner j = owner i := congrArg Sigma.fst h.symm
  let t : {k // owner k = owner i} := ⟨j,he⟩
  have hx (v : V) (k : I) (hk : owner k = v) :
      place owner k = ⟨v,(index owner v ⟨k,hk⟩).castSucc.succ⟩ := by
    subst v
    rfl
  rw [hx _ j he] at h
  have ih : index owner (owner i) ⟨i,rfl⟩ = index owner (owner i) t := by
    simpa [place,t] using h
  exact congrArg Subtype.val ((index owner _).injective ih)

variable [Fintype V]
theorem count_width : ∑ v, width owner v = Fintype.card I := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv owner), Fintype.card_sigma]
  rfl

theorem count_points : Fintype.card (Point owner) =
    Fintype.card I + 2*Fintype.card V := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,sum_add_distrib,count_width,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
  omega
theorem count_links : Fintype.card (Link owner) =
    Fintype.card I + Fintype.card V := by
  rw [Fintype.card_sigma]
  simp [sum_add_distrib,count_width]

omit [Fintype V] in
theorem const_on_chain {C : Type} (f : Point owner → C) (v : V)
    (hf : ∀ a : Link owner, a.1 = v → f (left owner a) = f (right owner a))
    (j : Fin (width owner v+2)) : f ⟨v,j⟩ = f (first owner v) := by
  induction j using Fin.induction with
  | zero => rfl
  | succ j ih => exact (hf ⟨v,j⟩ rfl).symm.trans ih

omit [Fintype V] in
theorem one_break {C : Type} (f : Point owner → C) (e : Link owner)
    (hh : f (first owner e.1) = f (last owner e.1))
    (hf : ∀ a : Link owner, a.1 = e.1 → a ≠ e → f (left owner a) = f (right owner a)) :
    f (left owner e) = f (right owner e) := by
  rcases e with ⟨v,i⟩
  have h₁ : ∀ j : Fin (width owner v+2), j.val ≤ i.val → f ⟨v,j⟩ = f (first owner v) := by
    intro j
    induction j using Fin.induction with
    | zero => exact fun _ => rfl
    | succ j ih =>
      intro hj
      simp only [Fin.val_succ] at hj
      have he : (⟨v,j⟩ : Link owner) ≠ ⟨v,i⟩ := by simp;intro h;subst j;omega
      exact (hf ⟨v,j⟩ rfl he).symm.trans (ih (by simp only [Fin.val_castSucc];omega))
  have h₂ : ∀ j : Fin (width owner v+2), i.val < j.val → f ⟨v,j⟩ = f (last owner v) := by
    intro j
    induction j using Fin.reverseInduction with
    | last => exact fun _ => rfl
    | cast j ih =>
      intro hj
      simp only [Fin.val_castSucc] at hj
      have he : (⟨v,j⟩ : Link owner) ≠ ⟨v,i⟩ := by simp;intro h;subst j;omega
      exact (hf ⟨v,j⟩ rfl he).trans (ih (by simp only [Fin.val_succ];omega))
  exact (h₁ i.castSucc le_rfl).trans (hh.trans (h₂ i.succ (by simp)).symm)

end
end Exchange.Chain
