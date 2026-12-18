import RP.Tempo.Original
import RP.Tempo.Five
namespace Tempo
open QCode
/-- The programs simulate the very same function on all inputs. Unit
counts are independent of input magnitudes. Binary time includes both
tape transfers as well as all execution in the middle. -/
structure Resource {I : Type} (size bits : I → ℕ) (x y : I → Word) : Prop where
  rational : ∃ p : Program, ∃ k : ℕ, ∀ i,
    (p.run .cells (x i)).1=y i ∧ (p.run .cells (x i)).2 ≤ (size i+2)^k
  binary : ∃ p : Stack.Cmd, ∃ k : ℕ, ∀ i,
    Stack.Complete p (Stack.encode (x i)) (Stack.encode (y i))
      (min ((bits i+2)^k) (((Stack.encode (x i)).length+2)^k))

theorem measure (x : Word) :
    Scale.limbs.size x ≤ (Stack.encode x).length ∧
    (Stack.encode x).length ≤ 6*Scale.limbs.size x+1 := by
  rw [Stack.encode,Bin.Cell.length]
  have h := Bin.amount_word x
  have he := Bin.size_word x
  unfold Bin.length at *
  omega

theorem by_word {I : Type} {s : I → Scale → ℕ} {x y : I → Word}
    (hx : ∀ m : Scale,Small (fun i => s i m) (fun i => m.size (x i)))
    (hf : ∀ m,Fast m x y) :
    Resource (fun i => s i .cells) (fun i => s i .limbs) x y := by
  constructor
  · obtain ⟨p,h,e⟩ := hf .cells
    obtain ⟨k,hk⟩ := (hx .cells).trans e
    exact ⟨p,k,fun i => ⟨h i,hk i⟩⟩
  obtain ⟨p,k,hk⟩ := Stack.bit_simulation (hf .limbs)
  obtain ⟨d,hd⟩ := ((hx .limbs).add (Small.const _ 2)).pow k
  refine ⟨p,max k d,fun i => Stack.more (hk i) (le_min ?_ ?_)⟩
  · exact (hd i).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right (measure (x i)).1 2) k).trans
    (Nat.pow_le_pow_right (by omega) (le_max_left ..))

namespace Source
open Finset R85 R85.Input
variable {A : Sheet → Type} [∀ p,QCode (A p)] {f : ∀ p,A p}

theorem Sheet.efficient (h : ∀ m,Ready m Sheet.supply f) :
    Resource Sheet.count Sheet.bits Sheet.supply (fun p => word (f p)) :=
  by_word (s:=Sheet.charge) Sheet.uniform (fun m => (h m).use)

structure Query extends Sheet where
  paid : Finset a.ID

namespace Query

def input (p : Query) := pair p.supply (word p.paid)

theorem same : Function.Injective input := by
  rintro ⟨p,X⟩ ⟨q,Y⟩ h
  change pair p.supply (word X)=pair q.supply (word Y) at h
  have he := congrArg first h
  rw [first_pair,first_pair] at he
  obtain rfl := Sheet.same he
  have hh := congrArg rest h
  rw [rest_pair,rest_pair] at hh
  obtain rfl := QCode.sep hh
  rfl

theorem uniform (m : Scale) :
    Small (fun p : Query => p.charge m) (fun p => m.size p.input) := by
  have hu := Sheet.uniform m |>.pull toSheet
  have hp : Small (fun p : Query => p.charge m) (fun p => p.a.edges.length) :=
    (Small.refl _).mono fun p => by cases m <;> simp only [Sheet.charge,Sheet.bits,Sheet.count] <;> omega
  have hw := hp.mul ((Small.const _ 4).add ((Small.const _ 2).mul (hp.add (Small.const _ 4))))
  apply (((Small.const _ 4).add ((Small.const _ 2).mul hu)).add hw).mono
  intro p
  apply (m.upper p.supply (word p.paid)).trans
  apply Nat.add_le_add_left
  have h₁ : p.paid.serial.length ≤ p.a.edges.length := by
    rw [length_serial]
    simpa only [Instance.ID,Fintype.card_fin] using card_le_univ p.paid
  refine (room.total m (l:=p.paid.serial) (x:=p.a.edges.length+4) ?_).trans
    (Nat.mul_le_mul_right _ h₁)
  exact fun i _ => (natural_header m i.val).trans (Nat.add_le_add_right i.isLt.le 4)

theorem given (m : Scale) :
    Given m input (fun p => p.a.core) := by
  have he : Refines m Sheet.supply input toSheet :=
    Fast.left (z:=fun p => word p.paid) (Fast.self ..)
  exact (Sheet.given m).via he

theorem prior (m : Scale) : Ready m input paid :=
  Fast.right (y:=fun p => p.supply) (Fast.self ..)

theorem efficient {A : Query → Type} [∀ p,QCode (A p)] {f : ∀ p,A p}
    (h : ∀ m,Ready m input f) :
    Resource (fun p : Query => p.count) (fun p => p.bits) input (fun p => word (f p)) :=
  by_word (s:=fun p => p.charge) uniform (fun m => (h m).use)

end Query
end Source
end Tempo
