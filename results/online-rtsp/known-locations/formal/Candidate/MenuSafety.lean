import Candidate.OrdinaryArea
import Candidate.SpecialCoverage
namespace OnlineRTSP.Enclose
open Listing Deterministic
variable {p X x y u v q w h a b : Rat} {t : Tile} {r s : Jet}
variable {i j : Nat} {c : Code} {l : Line}

def ExactTail (c : Code) (p X : Rat) :=
  4 < c.tag → c.j≠7 → X=1 → c.tag=6 ∧ c.q p X*X=p ∧ c.t≤1/2

structure Offered (i : Nat) (m : List Code) (p h X w : Rat) : Prop where
  available : Enabled i m p h X w
  details : ∀ c ∈ m, syntaxOK c=true ∧ ExactTail c p X

theorem exact_sample (s : Situation p h X w) (k : Within t p X) (ok : checkRate i t c=true) :
    syntaxOK c=true ∧ ExactTail c p X := by
  obtain ⟨bounds,v⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨bounds,?_⟩
  intro tag j e
  rw [ite_eq_right (show ¬c.tag<4 by omega)] at v
  obtain ⟨r,z⟩ := Bool.and_eq_true_iff.mp v
  rw [ite_eq_right (show ¬c.tag=4 by omega)] at z
  simp only [saleTest,Bool.and_eq_true] at z
  have d := post_sale k (portion k r) s z.1.1.1
  have b : c.tag=6 := by
    apply Classical.byContradiction;intro q
    have := k.markY.pos (d.positive j q);grind
  have ⟨_,l,_,f,_⟩ := sixth_at (portion k r) b s.live s.cap
  exact ⟨b,by grind,l⟩

theorem ordinary_offer {z : Chart} {m : List Code} (k : Within t p X) (s : Situation p h X w)
    (need : h ≤ p) (ok : ordinary i t z m=true) : Offered i m p h X w :=
  ⟨ordinary_valid k s need ok,fun _ h => exact_sample s k
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _ h)⟩

def notch := quantum/2-quantum/2048
def tip := quantum/1024
def markedCorner (i : Nat) (t : Tile) :=
  decide (i=0 ∧ notch≤t.x.lo ∧ t.y.hi≤tip)

theorem corner_offer (k : Within t p X) (s : Situation p h X w)
    (ok : markedCorner i t=true) : Offered i cornerCodes p h X w := by
  obtain ⟨l,b,d⟩ := of_decide_eq_true ok
  have a := Rat.le_trans (read_mono.mpr b) k.horizontal.1
  have u := Rat.le_trans k.vertical.2 (read_mono.mpr d)
  rw [show read notch=1/2-1/2048 by decide +kernel] at a
  rw [show read tip=1/1024 by decide +kernel] at u
  refine ⟨at_special l a u s,fun c r => ⟨?_,fun _ _ f => False.elim (by grind)⟩⟩
  simp only [cornerCodes,List.mem_cons,List.not_mem_nil,or_false] at r
  rcases r with rfl|rfl|rfl|rfl <;> decide +kernel

end OnlineRTSP.Enclose
