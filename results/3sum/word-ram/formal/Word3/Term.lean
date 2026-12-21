import Word3.Rule

/-! Expression trees with bounded loads. The compiler allocates a fixed
interval of scratch words. The address and value of a store are evaluated
in disjoint stages. Program size does not depend on an array length. -/
namespace Word3.Ram

inductive Term where
  | constant (z : Int)
  | reg (i : Nat)
  | mem (a : Term)
  | port (a : Term)
  | op (f : Op) (a b : Term)
  | choose (c yes no : Term)

namespace Term

def val (I m : Store) : Term → Int
  | .constant z => z
  | .reg i => m i
  | .mem a => m (a.val I m).toNat
  | .port a => I (a.val I m).toNat
  | .op f a b => f.eval (a.val I m) (b.val I m)
  | .choose c x y => if c.val I m = 0 then x.val I m else y.val I m

def code (p : Nat) : Term → Code
  | .constant z => .atom (.const p z)
  | .reg i => .atom (.copy p i)
  | .mem a => .seq (a.code p) (.atom (.load p p))
  | .port a => .seq (a.code p) (.atom (.input p p))
  | .op f a b => .seq (a.code p) (.seq (b.code (p+1)) (.atom (.bin p f p (p+1))))
  | .choose c x y => .seq (c.code p) (.test p (x.code p) (y.code p))

def height : Term → Nat
  | .constant _ | .reg _ => 1
  | .mem a | .port a => a.height
  | .op _ a b => max a.height (b.height + 1)
  | .choose c a b => max c.height (max a.height b.height)

theorem height_pos (e : Term) : 0 < e.height := by
  induction e <;> simp only [height] <;> omega

def charge : Term → Nat
  | .constant _ | .reg _ => 16
  | .mem a | .port a => a.charge + 17
  | .op _ a b => a.charge + b.charge + 18
  | .choose c a b => c.charge + max a.charge b.charge + 4

def External (lo hi i : Nat) := i < lo ∨ hi ≤ i

def Ready (D : Device) (m : Store) (l h : Nat) : Term → Prop
  | .constant z => z.natAbs ≤ D.limit
  | .reg i => i < D.words ∧ External l h i ∧ (m i).natAbs ≤ D.limit
  | .mem a => a.Ready D m l h ∧ SafeIndex D.words (a.val D.input m) ∧
      External l h (a.val D.input m).toNat ∧ (m (a.val D.input m).toNat).natAbs ≤ D.limit
  | .port a => a.Ready D m l h ∧ SafeIndex D.length (a.val D.input m) ∧
      (D.input (a.val D.input m).toNat).natAbs ≤ D.limit
  | .op f a b => a.Ready D m l h ∧ b.Ready D m l h ∧
      (f.eval (a.val D.input m) (b.val D.input m)).natAbs ≤ D.limit
  | .choose c a b => c.Ready D m l h ∧
      (if c.val D.input m = 0 then a.Ready D m l h else b.Ready D m l h)

variable {D : Device} {m n : Store} {l h i j p : Nat} {e : Term}

theorem Ready.width (r : Ready D m l h e) : (val D.input m e).natAbs ≤ D.limit := by
  induction e with
  | constant => exact r
  | reg => exact r.2.2
  | mem => exact r.2.2.2
  | port | op => exact r.2.2
  | choose c a b _ ia ib =>
    simp only [Ready] at r
    rw [val]
    split <;> rename_i h
    · exact ia (by simpa only [h,↓reduceIte] using r.2)
    · exact ib (by simpa only [h,↓reduceIte] using r.2)

theorem Ready.transfer (r : Ready D m l h e) (g : Keep m n l h) :
    Ready D n l h e ∧ val D.input n e = val D.input m e := by
  induction e with
  | constant => exact ⟨r,rfl⟩
  | reg i =>
    obtain ⟨a,b,c⟩ := r
    exact ⟨⟨a,b,(g _ b).symm ▸ c⟩,g _ b⟩
  | mem a ih =>
    obtain ⟨r,s,t,v⟩ := r
    obtain ⟨r',q⟩ := ih r
    simp only [Ready,val,q,g _ t]
    exact ⟨⟨r',s,t,v⟩,trivial⟩
  | port a ih =>
    obtain ⟨r,s,t⟩ := r
    obtain ⟨r',q⟩ := ih r
    simp only [Ready,val,q]
    exact ⟨⟨r',s,t⟩,trivial⟩
  | op f a b ia ib =>
    obtain ⟨r,s,t⟩ := r
    obtain ⟨r',q⟩ := ia r
    obtain ⟨s',w⟩ := ib s
    simp only [Ready,val,q,w]
    exact ⟨⟨r',s',t⟩,trivial⟩
  | choose c a b ic ia ib =>
    obtain ⟨r,s⟩ := r
    obtain ⟨r',q⟩ := ic r
    simp only [Ready,val,q]
    by_cases t : c.val D.input m = 0
    · simp only [t, ↓reduceIte] at s ⊢
      exact ⟨⟨r',(ia s).1⟩,(ia s).2⟩
    · simp only [t, ↓reduceIte] at s ⊢
      exact ⟨⟨r',(ib s).1⟩,(ib s).2⟩

end Term
end Word3.Ram
