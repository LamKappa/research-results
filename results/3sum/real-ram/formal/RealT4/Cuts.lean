import RealT4.Fields

noncomputable section
namespace RealT4.Circuit
open RealT4.Machine
variable {I X A B Q : Type} [Fmt X] [Fmt A] [Fmt B] [Fmt Q]
  {C : Context I X}

structure Width (C : Context I X) where
  n : I → ℕ
  get : Eval C.unit n
  small : Tiny C n
  fits : Short C (fun i => 2^n i)

def Width.publicSize (C : Context I X) (k : ℕ) : Width C where
  n := fun i => addr (C.level i) k
  get := C.unit.address k
  small := addressCost C k
  fits := ⟨k+3,fun i => Nat.pow_le_pow_right (by decide)
    (show addr (C.level i) k ≤ (C.level i+1)*(k+3) by unfold addr; nlinarith)⟩

def Width.per (w : Width C) {J E : Type} [Fmt E] (D : Context J E) (r : J → I)
    (he : ∀ j, D.level j = C.level (r j)) (f : Eval D.unit (fun j => C.data (r j))) :
    Width D where
  n := fun j => w.n (r j)
  get := Eval.unitUse (C:=C) w.get D.unit r he f
  small := ⟨w.small.k,fun j => by
    change w.n _ ≤ bill (D.level j) 0 _
    rw [he];exact w.small.le _⟩
  fits := ⟨w.fits.k,fun j => by rw [he];exact w.fits.le _⟩

def Width.power (w : Width C) {J E : Type} [Fmt E] (D : Context J E) (r : J → I)
    (he : ∀ j, D.level j=C.level (r j)) {t : J → ℕ} (p : Eval D t)
    (ht : ∀ j, t j < w.n (r j)) : Eval D (fun j => 2^t j) := by
  apply p.pow2
  · refine ⟨w.small.k,fun j => ?_⟩
    change t j ≤ bill (D.level j) 0 _
    rw [he]
    exact (ht j).le.trans (w.small.le _)
  · refine ⟨w.fits.k,fun j => ?_⟩
    rw [he]
    exact (Nat.pow_le_pow_right (by decide) (ht j).le).trans (w.fits.le _)

def placeKey (inner : Bool) (k : ℕ) (z : ℤ) : Edge :=
  if inner then (0,k,z) else (k,0,z)
def Eval.place {k : I → ℕ} {z : I → ℤ} (inner : Bool)
    (a : Eval C k) (b : Eval C z) : Eval C (fun i => placeKey inner (k i) (z i)) := by
  cases inner
  · exact a.both ((C.const 0).both b)
  · exact (C.const 0).both (a.both b)

def bitWeight (side : Bool) (x t : ℕ) : ℤ :=
  if side then (if Sep.lower x t then 0 else 1) else (if Sep.lower x t then 1 else 0)

def cutRole (w : Width C) (a : Field C A ℕ) (inner side : Bool) : Role C w.n A where
  atLevel i t x := placeKey inner (Sep.region (a.val i x) t) (bitWeight side (a.val i x) t)
  emit := by
    intro J E inst D r he env t p ht x g
    let q := a.cpu D r he env g
    let u := q.div (w.power D r he p ht)
    let k := u.div (D.const 2)
    let cond := (u.mod (D.const 2)).eq (D.const 0)
    have reg : Eval D (fun j => Sep.region (a.val (r j) (x j)) (t j)) :=
      k.change (fun _ => (Sep.shrink _ _).symm)
    apply Eval.place inner reg
    cases side
    · exact cond.one.change (fun _ => by simp [bitWeight,Sep.lower,Sep.high]; rfl)
    · exact (cond.branch (D.int 0) (D.int 1)).change
        (fun _ => by simp [bitWeight,Sep.lower,Sep.high]; rfl)

def sameEdge (w : Width C) (A : Type) [Fmt A] : Role C w.n A where
  atLevel _ _ _ := (0,0,1)
  emit D _ _ _ _ _ _ _ _ := (D.const 0).both ((D.const 0).both (D.int 1))

def Form.ltAB (w : Width C) (a : Field C A ℕ) (b : Field C B ℕ) (Q : Type) [Fmt Q] :
    Form C A B Q :=
  ⟨w.n,w.get,w.small,cutRole w a true false,cutRole w b true true,sameEdge w Q⟩

def Form.ltAQ (w : Width C) (a : Field C A ℕ) (B : Type) [Fmt B] (q : Field C Q ℕ) :
    Form C A B Q :=
  ⟨w.n,w.get,w.small,cutRole w a false false,sameEdge w B,cutRole w q false true⟩

def Form.ltBQ (w : Width C) (A : Type) [Fmt A] (b : Field C B ℕ) (q : Field C Q ℕ) :
    Form C A B Q :=
  ⟨w.n,w.get,w.small,sameEdge w A,cutRole w b false false,cutRole w q true true⟩

private theorem stepAB (x y t : ℕ) :
    hit (0,Sep.region x t,bitWeight false x t) (0,Sep.region y t,bitWeight true y t)
      (0,0,1) = if Sep.cut x y t then 1 else 0 := by
  simp only [hit,contribution,ask,bitWeight,Sep.cut]
  split_ifs <;> grind
private theorem stepAQ (x y t : ℕ) :
    hit (Sep.region x t,0,bitWeight false x t) (0,0,1)
      (Sep.region y t,0,bitWeight true y t) = if Sep.cut x y t then 1 else 0 := by
  simp only [hit,contribution,ask,bitWeight,Sep.cut]
  split_ifs <;> grind
private theorem stepBQ (x y t : ℕ) :
    hit (0,0,1) (Sep.region x t,0,bitWeight false x t)
      (0,Sep.region y t,bitWeight true y t) = if Sep.cut x y t then 1 else 0 := by
  simp only [hit,contribution,ask,bitWeight,Sep.cut]
  split_ifs <;> grind

theorem Form.ltAB_val (w : Width C) (a : Field C A ℕ) (b : Field C B ℕ)
    (i : I) (x : A) (y : B) (z : Q) (hy : b.val i y < 2^w.n i) :
    (Form.ltAB w a b Q).value i x y z = if a.val i x < b.val i y then 1 else 0 := by
  simp only [value,ltAB,cutRole,sameEdge,placeKey,ite_true,stepAB]
  exact Sep.indicator hy

theorem Form.ltAQ_val (w : Width C) (a : Field C A ℕ) (q : Field C Q ℕ)
    (i : I) (x : A) (y : B) (z : Q) (hz : q.val i z < 2^w.n i) :
    (Form.ltAQ w a B q).value i x y z = if a.val i x < q.val i z then 1 else 0 := by
  simp only [value,ltAQ,cutRole,sameEdge,placeKey,Bool.false_eq_true,ite_false,stepAQ]
  exact Sep.indicator hz

theorem Form.ltBQ_val (w : Width C) (b : Field C B ℕ) (q : Field C Q ℕ)
    (i : I) (x : A) (y : B) (z : Q) (hz : q.val i z < 2^w.n i) :
    (Form.ltBQ w A b q).value i x y z = if b.val i y < q.val i z then 1 else 0 := by
  simp only [value,ltBQ,cutRole,sameEdge,placeKey,ite_true,Bool.false_eq_true,ite_false,stepBQ]
  exact Sep.indicator hz

end RealT4.Circuit
