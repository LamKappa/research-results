import RP.SF165LP.Base
import RP.SF167.Binary

/-!
Explicit rows of the journal LP. Every order slot has its own
descendants, with a common refund column per observed signature at the
parent. The extra outer level represents the support at the empty prefix.
-/
namespace R65.Journal
noncomputable section
open R67 R67.Matrix R67.Matrix.Form Finset
open scoped Classical

abbrev Key (E D : Type) := R67.Matrix.Id E D

def zeroCode : R67.Slot := ⟨0, by decide⟩
def bitCode : Bool → R67.Slot
  | false => zeroCode
  | true => ⟨1, by decide⟩

def bits (j : Sale.Slot) : List R67.Slot :=
  (R67.Wire.nat j.val).map bitCode

def emb {E D : Type} (j : Sale.Slot) (i : Key E D) : Key E D :=
  .child zeroCode ((bits j).foldr R67.Matrix.Id.child i)

def edgeGate (E D : Type) [Fintype E] [QCode E] (σ : Key E D → Key E D) :
    Rows (Key E D) :=
  each univ fun e => [⟨var (σ (.edge e)),var (.edge e)⟩]

variable {V E D : Type} [Fintype V] [Fintype E] [Fintype D]
  [DecidableEq V] [DecidableEq E] [DecidableEq D]
  [QCode V] [QCode E] [QCode D]
  (g : Net V E D) (a : R67.Front E D) (av : Finset E → ℚ) (es : List E)

def caps (P : Finset E) : Rows (Key E D) :=
  each (observed g es P) fun i =>
    [⟨constant 0,var (.refund i)⟩,⟨var (.refund i),constant (Sale.refundCap*R67.LP.y g es P i)⟩]

def charges (P : Finset E) : Rows (Key E D) :=
  let Y := g.ordinaryY es P
  let T := total g R67.Matrix.Id.edge
  let A := var (.top : Key E D)
  [⟨constant 0,A⟩,
   ⟨constant (av P),
     ((constant (2*Cfg.μ*Cfg.u*Y)).plus (times (Clock.k'+Clock.err) T)).plus
       (times (Cfg.μ*Cfg.p) A)⟩,
   ⟨((times Cfg.p A).shift (Cfg.p*(a P).C g)).plus (times (-Sale.J) (earnings g a es P)),
      (times (2*Cfg.u) (T.shift (-Y))).plus (times Cfg.ν T)⟩]

def claimForm (P : Finset E) (t : Sale.Slot) : Form (Key E D) :=
  Form.sum ((invoice g a es P t).claim ∩ observed g es P) R67.Matrix.Id.refund (fun _ => 1)

def across (P : Finset E) (t : Sale.Slot) : Rows (Key E D) :=
  let T := total g R67.Matrix.Id.edge
  edgeGate E D (emb t) ++ [⟨(T.rename (emb t)).plus (claimForm g a es P t),T⟩]

def tree : ℕ → Finset E → Rows (Key E D)
  | 0,P => supports g P
  | n+1,P =>
      supports g P ++ (if g.serves P then [] else
        (caps g es P ++ charges g a av es P) ++
          each univ (fun t : Sale.Slot => across g a es P t ++
            renamed (emb t) (tree n (nextP g a es P t))))

def matrix (n : ℕ) : R67.Matrix.Problem E D :=
  ⟨total g R67.Matrix.Id.original, root E D ++ (supports g ∅ ++
    (if g.possible then
      edgeGate E D (.child zeroCode) ++ renamed (.child zeroCode) (tree g a av es n g.free)
     else []))⟩

end
end R65.Journal
