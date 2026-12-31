import BOne.StableSort
import BOne.Layer
import Word3.SeriesJoin

/-! Addresses for the cyclic dealing of the stable sort. No
additional promise on the distribution of the shape is used. -/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option synthInstance.maxSize 8192
namespace BOne.Round
open Word3 Word3.Ram BOne.Shell BOne.Flag
variable {X A : Type} {J : ℕ} {C : Context X} {m : X → ℕ}
    {f : (x : X) → Shape J (J*m x)}

theorem subtype {v : X → A} (h : Static C v) {P : A → Prop} (p : ∀ x, P (v x)) :
    Static C (fun x => (⟨v x,p x⟩ : Subtype P)) := by
  classical
  intro g
  have a := h (fun i => if k : P i then g ⟨i,k⟩ else 0)
  exact a.change fun x => dite_eq_left (p x)

theorem into [Fintype A] (w : Width C m)
    (h : Series C (N:=fun x => J*m x) f)
    {v : (x : X) → Fin (J*m x) → A} (t : Series C v) :
    Series C (N:=m) (fun x => chunk (f x) A (v x)) := by
  constructor
  intro Y E π e j hj
  apply Static.pi
  intro i
  exact t.get e (fun y => deal (f (π y)) (j y,i))
    (sorted ((w.left J).pull e) (h.pull e) (fun y => finProdFinEquiv (i,j y))
      (hj.add ((e.nat w.read).mul (.const E i.val))))

theorem outof [Fintype A] (w : Width C m)
    (h : Series C (N:=fun x => J*m x) f)
    {v : (x : X) → Fin (m x) → Fin J → A} (t : Series C v) :
    Series C (N:=fun x => J*m x) (fun x => (chunk (f x) A).symm (v x)) := by
  constructor
  intro Y E π e j hj
  let a := fun y => (deal (f (π y))).symm (j y)
  have k := inverse ((w.left J).pull e) (h.pull e) j hj
  have s : NatFast E (fun y => (a y).1.val) :=
    k.mod (e.nat w.read) (fun y => Nat.zero_lt_of_lt (a y).1.isLt)
  have b : Static E (fun y => (a y).2) :=
    Static.decode Fin.val Fin.val_injective (k.div (e.nat w.read))
  exact ((t.get e (fun y => (a y).1) s).pair b).map (fun z => z.1 z.2)

variable {P V O K : Type} [Field K] [AddCommGroup V] [Module K V]
    {b : ℕ} (N : Names P O (Grid V J)) (g : Change K V J)
    (hb : b ≤ J)

theorem out [Fintype P] (w : Width C m)
    (h : Series C (N:=fun x => J*m x) f)
    (ne : ∀ x, coeff (b*(J*m x)) (f x) ≠ 0)
    {v : (x : X) → Fin (J*m x) → P} (t : Series C v) :
    Series C (N:=m) (fun x => output N g hb (f x) (ne x) (v x)) := by
  have a := into w h h
  have p := into w h t
  constructor
  intro Y E π e j hj
  have i : Static E (fun y => (⟨group (f (π y)) (j y),balanced hb _ (ne (π y)) _⟩ : Bounded J b)) :=
    subtype (P:=fun u => degree u ≤ (b+2)*J) (a.get e j hj)
      (fun y => balanced hb _ (ne (π y)) _)
  exact (i.pair (p.get e j hj)).map fun u => (⟨u.1,slot N g u.1.1 u.2⟩ : Letters O V J b)

end BOne.Round
