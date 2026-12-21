import Word3.RankModulus

/-! Uniform scalar RAM programs for testing the modulus. All enumerations
are data-dependent loops, including the inner coefficient comparisons. -/

namespace Word3.Rank.Scalar.Degree
open Finset Packed

variable {A : Type} {C : Context A} {p : ℕ} [hp : Fact p.Prime]
variable {U V N B : A → ℕ} (L : Degree C p)

def prod (u : Calc C U) (v : Calc C V) (n : Calc C N) :
    Calc C (fun x => productCoeff p (L.len x) (U x) (V x) (N x)) :=
  L.count.sum (fun x i => ∑ j ∈ range (L.len x),
    if i+j = N x then digit p (L.len x) (U x) i * digit p (L.len x) (V x) j else 0)
    (fun F a ha =>
      let D := L.under L.len F a ha
      let i := L.count.index F a ha
      let x := D.extract (u.under L.len F a ha) i
      let v' := v.under L.len F a ha
      let n' := n.under L.len F a ha
      D.count.sum (fun z j =>
        if z.2.val+j = N z.1 then digit p (L.len z.1) (U z.1) z.2.val *
          digit p (L.len z.1) (V z.1) j else 0)
        (fun G b hb =>
          let D' := D.under D.len G b hb
          let j := D.count.index G b hb
          let y := D'.extract (v'.under D.len G b hb) j
          let ok := ((i.under D.len G b hb).add j).eq (n'.under D.len G b hb)
          (ok.branch (Calc.const _ 0) ((x.under D.len G b hb).mul y)).congr fun z => by
            by_cases he : z.1.2.val + z.2.val = N z.1.1 <;> simp [he,D,D',under]))

def test (b : Calc C B) (u : Calc C U) (v : Calc C V) :
    Calc C (fun x => (productTest p (L.len x) (B x) (U x) (V x)).toNat) :=
  let bound := ((Calc.const C 2).mul L.count).add (Calc.const C 1)
  bound.all (fun x n => decide (((if n = L.len x then 1 else 0) +
    digit p (L.len x) (B x) n) % p = productCoeff p (L.len x) (U x) (V x) n % p))
    (fun F a ha =>
      let N := fun x => 2 * L.len x + 1
      let D := L.under N F a ha
      let n := bound.index F a ha
      let left := ((n.eq D.count).add (D.extract (b.under N F a ha) n)).mod
        (Calc.const _ p) (fun _ => hp.out.pos)
      let right := (D.prod (u.under N F a ha) (v.under N F a ha) n).mod
        (Calc.const _ p) (fun _ => hp.out.pos)
      (left.eq right).congr fun _ => by simp [D,under,Bool.toNat])

def passesCode (b : Calc C B) :
    Calc C (fun x => (acceptable p (L.len x) (B x)).toNat) :=
  let Q := fun x => p ^ L.len x
  L.size.all (fun x u => (List.range (Q x)).all fun v =>
    !productTest p (L.len x) (B x) u v)
    (fun F a ha =>
      let D := L.under Q F a ha
      let u := L.size.index F a ha
      let b' := b.under Q F a ha
      D.size.all (fun z v => !productTest p (L.len z.1) (B z.1) z.2.val v)
        (fun G t ht =>
          let R := fun z => p ^ D.len z
          let D' := D.under R G t ht
          let v := D.size.index G t ht
          let ok := D'.test (b'.under R G t ht) (u.under R G t ht) v
          (ok.eq (Calc.const _ 0)).congr fun z => by
            simp [D,D',under,Bool.toNat]))

def searchCode : Calc C (fun x => search p (L.len x)) :=
  L.size.find (fun x b => acceptable p (L.len x) b)
    (fun F a ha => (L.under (fun x => p ^ L.len x) F a ha).passesCode (L.size.index F a ha))

end Word3.Rank.Scalar.Degree
