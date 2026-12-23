import Candidate.MarkedValues
namespace OnlineRTSP.Enclose
open Listing Deterministic

def bPivot := (fixed 297 1000).lo
def waitRate := num bPivot
def startRate (i : Nat) (t : Tile) := (coeff i).mul t.P
def cost (i : Nat) (t : Tile) := expense i t.P t.X

def earlyCheck (i : Nat) (t : Tile) (c : Code) :=
  if c.tag=0 then decide (i≠c.j ∧ c.j<6) else
  if c.tag=1 then decide (bPivot<t.x.lo ∧ c.j≤6) else true

def earlyLine (i : Nat) (t : Tile) (c : Code) : Line :=
  let G := cost i t
  let M := startRate i t
  if c.tag=0 then ⟨G.sub (cost c.j t),zero,(startRate c.j t).sub M⟩ else
  if c.tag=1 then
    let m := if c.sign then (coeff c.j).mul waitRate else zero
    ⟨((((G.add waitRate).sub t.P).sub (expense c.j waitRate t.X)).sub
      (m.mul (t.P.sub waitRate))),zero,m.sub M⟩ else
  if c.tag=2 then ⟨G.sub t.P,zero,one.sub M⟩ else
    ⟨G.sub (twice.mul t.P.squared),zero,(twice.mul t.P).sub M⟩
variable {p X x y u v q w h a b : Rat} {t : Tile} {r s : Jet}
variable {i j : Nat} {c : Code} {l : Line}

theorem Within.cost (k : Within t p X) (i : Nat) :
    Marks t p X (cost i t) (loss i p X) := k.markP.expense k.markX i

theorem Within.start (k : Within t p X) (i : Nat) :
    Marks t p X (startRate i t) ((row i).price*p) := (mr ..).mul k.markP

theorem read_pivot : read bPivot=pivot := by decide +kernel

theorem early (k : Within t p X) (tag : c.tag<4) (ok : earlyCheck i t c=true) :
    Certified i t p h X w c (earlyLine i t c) := by
  have G := k.cost i;have M := k.start i;have P := k.markP
  have z := mz t p X;have d := m2 t p X
  have r : Marks t p X waitRate pivot :=
    Marks.move (x:=read bPivot) ⟨_,jnum ..⟩ read_pivot
  by_cases u : c.tag=0
  · have m : c.j<6 := by simp only [earlyCheck,ite_eq_left u,decide_eq_true_eq] at ok;exact ok.2
    refine ⟨by simp [Code.OK,u,m],fun f => ?_⟩
    rw [earlyLine,ite_eq_left u]
    refine ⟨_,_,_,G.sub (k.cost c.j),z,(k.start c.j).sub M,?_⟩
    rw [Code.value,ite_eq_left u] at f
    unfold guarantee at f;grind
  by_cases v : c.tag=1
  · simp only [earlyCheck,ite_eq_right u,ite_eq_left v,decide_eq_true_eq] at ok
    have lt : pivot < p := by
      have a := positive (show 0<t.x.lo-bPivot by omega)
      rw [read_minus,read_pivot] at a
      have b := k.horizontal.1;grind
    have m : Marks t p X (if c.sign then (coeff c.j).mul waitRate else zero)
        (if c.sign then (row c.j).price*pivot else 0) := by
      split
      · exact (mr ..).mul r
      · exact z
    refine ⟨by simp [Code.OK,v,lt,ok.2],fun f => ?_⟩
    simp only [earlyLine,ite_eq_right u,ite_eq_left v]
    refine ⟨_,_,_,(((G.add r).sub P).sub (r.expense k.markX c.j)).sub (m.mul (P.sub r)),z,m.sub M,?_⟩
    simp only [Code.value,ite_eq_right u,ite_eq_left v,askWait,guarantee] at f
    cases o : c.sign <;> simp only [o,ite_true,Bool.false_eq_true,ite_false] at f ⊢ <;> grind
  by_cases e : c.tag=2
  · refine ⟨by simp [Code.OK,e],fun f => ?_⟩
    simp only [earlyLine,ite_eq_right u,ite_eq_right v,ite_eq_left e]
    refine ⟨_,_,_,G.sub P,z,(m1 ..).sub M,?_⟩
    simp only [Code.value,ite_eq_right u,ite_eq_right v,ite_eq_left e,guarantee] at f;grind
  have b : c.tag=3 := by omega
  refine ⟨by simp [Code.OK,b],fun f => ?_⟩
  simp only [earlyLine,ite_eq_right u,ite_eq_right v,ite_eq_right e]
  refine ⟨_,_,_,G.sub (d.mul P.sq),z,(d.mul P).sub M,?_⟩
  simp only [Code.value,ite_eq_right u,ite_eq_right v,ite_eq_right e,ite_eq_left b,curve_six] at f
  unfold guarantee at f;unfold sq;grind

end OnlineRTSP.Enclose
