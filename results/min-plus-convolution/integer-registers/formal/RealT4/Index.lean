module

public import Std

@[expose] public section

/- This file uses only the Lean 4 standard library. -/
namespace RealT4

/-- The property required of the row codes, including indices that repeat. -/
def NoMid {ι : Type} (a : ι → Nat) : Prop :=
  ∀ i j t, a i + a j = 2 * a t → i = t ∧ j = t

def place (D K i b u : Nat) : Nat := (i * D + b) * K + u

theorem radix {x y b c k : Nat} (hb : b < k) (hc : c < k) :
    x * k + b = y * k + c ↔ x = y ∧ b = c := by
  constructor
  · intro h
    have strict : ∀ a d u v : Nat, u < k → a < d → a*k + u < d*k + v := by
      intro a d u v hu ha
      have ht := Nat.mul_le_mul_right k ha
      rw [Nat.succ_mul] at ht
      omega
    have hxy : x = y := by
      have := strict x y b c hb
      have := strict y x c b hc
      omega
    subst y
    exact ⟨rfl, Nat.add_left_cancel h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- A request number is injective within its row. It need not be injective across rows. -/
theorem requestedPlace {ι κ : Type} {a : ι → Nat} (hm : NoMid a)
    (id : ι → κ → Nat) (req : ι → κ → Prop)
    (hinj : ∀ i j l, req i j → req i l → id i j = id i l → j = l)
    {D K u v : Nat} {i r t : ι} {j l : κ}
    (hr : req r j) (ht : req t l) (br : id r j < D) (bt : id t l < D)
    (hu : u < K) (hv : v < K) :
    place D K (a i + a r) (id r j) u = place D K (2 * a t) (id t l) v ↔
    i = t ∧ r = t ∧ j = l ∧ u = v := by
  unfold place
  rw [radix hu hv, radix br bt]
  constructor
  · rintro ⟨⟨h, he⟩, rfl⟩
    obtain ⟨rfl,rfl⟩ := hm i r t h
    exact ⟨rfl, rfl, hinj _ _ _ hr ht he, rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨⟨(Nat.two_mul _).symm, rfl⟩, rfl⟩

end RealT4
