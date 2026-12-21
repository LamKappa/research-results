import Word3.Numbering
import Word3.Collision
import Word3.Output

/-! A four-word destination per original occurrence of a target. The
two collision totals and their witnessed pairs come from scans of the
same rejected-key lists. A count selects a witness even if weights cancel. -/
set_option autoImplicit false
namespace Word3.AnswerVector
open Carry Grouped Labels Select Readback Rank

variable {d p b κ n w h l K : ℕ} [Fact p.Prime] {x : Instance}

def fields (u : Row) (r : ℕ) : ℤ :=
  if r=0 then u.count else if r=1 then u.weight else if r=2 then u.left else u.right

def serialize (x : Instance) (a : Fin x.c → Row) : Ram.Store :=
  fun i => if h : i/4 < x.c then fields (a ⟨i/4,h⟩) (i%4) else 0

theorem address (a : Fin x.c → Row) (k : Fin x.c) {j : ℕ} (hj : j < 4) :
    serialize x a (4*k.val+j) = fields (a k) j := by
  simp only [serialize,show (4*k.val+j)/4 = k.val by omega,
    show (4*k.val+j)%4 = j by omega, k.isLt,↓reduceDIte]

theorem serialized (x : Instance) (a : Fin x.c → Row) : Serialized x a (serialize x a) :=
  fun k => ⟨address a k (by decide : 0<4),address a k (by decide : 1<4),
    address a k (by decide : 2<4),address a k (by decide : 3<4)⟩

def scanSheet (x : Instance) (b m : ℕ) (k : Fin x.c)
    (tags : Pattern d → Tags (Dig p h) (Dig p l))
    (cells : Pattern d → Dig p h → Cell.Tables) (q : Pattern d) : Sheet (Dig p h) :=
  ⟨Collision.read x (tags q) b m (x.C k) q false,
   Collision.read x (tags q) b m (x.C k) q true,cells q⟩

def assemble (x : Instance) (b m K : ℕ) (k : Fin x.c)
    (tags : Pattern d → Tags (Dig p h) (Dig p l))
    (cells : Pattern d → Dig p h → Cell.Tables) : Row :=
  finish b m K (x.C k) tags
    (Collision.access x b m (x.C k) tags (Numbering.order (Numbering.labels p l)))
    (scanSheet x b m k tags cells) (Numbering.order (Numbering.lanes d p h))
    (getRef x)

theorem assemble_ok (hx : Admissible x n κ w) (hb : 0 < b) (hp : 4*b < p)
    (hd : 4*n^κ < b^(d+1)) (k : Fin x.c)
    {tags : Pattern d → Tags (Dig p h) (Dig p l)} {s : Pattern d → Sheet (Dig p h)}
    (hs : Consistent x b (n^κ) p K (x.C k) tags s) :
    row x k (assemble x b (n^κ) K k tags fun q => (s q).data) := by
  apply finish_correct (Numbering.complete _) hx hb hp hd
  · exact ⟨fun q => Collision.read_eq hx hb hd k (tags q) q false,
      fun q => Collision.read_eq hx hb hd k (tags q) q true,hs.entries,hs.bound,hs.projection⟩
  · exact Collision.ready hx hb hd _ _ (Numbering.complete _).mem

theorem send {D : Ram.Device} {m : Ram.Store} {src : ℕ}
    (a : Fin x.c → Row) (ha : ∀ k, row x k (a k))
    (room : Copy.Room D src (4*x.c) (serialize x a))
    (h0 : m 0 = ((4*x.c:ℕ):ℤ)) (h1 : m 1 = (src:ℤ))
    (data : ∀ i < 4*x.c+6, m (src+i) = serialize x a i) :
    Ram.Achieves D Copy.output m (260+288*(4*x.c)) x.Answers := by
  apply (Copy.finish room h0 h1 data).imp
  intro out hs
  apply serialized_correct ha
  intro k
  have H := serialized x a k
  rw [hs _ (by omega), hs (4*k.val+1) (by omega), hs (4*k.val+2) (by omega),
      hs (4*k.val+3) (by omega)]
  exact H

end Word3.AnswerVector
