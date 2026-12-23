import StaticCore.BitLength
namespace OnlineRTSP.Bit
open Stack

def bump (n : Nat) (d : Bool) := if d then n+1 else 0

theorem marker_formula (l : Bits) :
    countMarker l = (l.foldr (fun d n => bump n d) 0,
      l.drop (l.foldr (fun d n => bump n d) 0 + 1)) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    cases d
    · rfl
    · rw [countMarker,ih,List.foldr_cons]
      simp [bump]

theorem bump_bound (l : Bits) : l.foldl bump 0 ≤ l.length := by
  suffices r : ∀ n, l.foldl bump n ≤ l.length+n by simpa using r 0
  induction l with
  | nil => simp
  | cons a l ih =>
    intro n;rw [List.foldl_cons,List.length_cons]
    have h := ih (bump n a)
    cases a <;> simp [bump] at h ⊢ <;> omega

theorem val_digits (n : Nat) :
    (if n=0 then [false] else binary n)=little n (digits n) := by
  split
  · subst n;rfl
  · rename_i h;simp [binary,h]

variable {I : Type} {N : I → Nat} {s : I → Expr} {l : I → Bits} {a : I → Nat} {x : I → Rat}

theorem Ready.marker (d : Ready N s l) : Ready N s (fun i => countMarker (l i)) := by
  have limit : SmallSteps N (fun i => (l i).reverse) (fun _ => 0) (fun _ => bump) := by
    apply (((Bounded.const _ 4).times (d.rev.reindex AtStep.i).bound).plus
      (Bounded.const _ 5)).le
    intro j
    simp only [AtStep.acc]
    have := j.len_le
    have e := (width_nat (j.prev.foldl bump 0)).2
    have := Nat.log2_le_self (j.prev.foldl bump 0)
    have := bump_bound j.prev;unfold OnlineRTSP.digits at e
    omega
  have r := d.rev.foldWith (d.const 0) limit (fun u n _ =>
    u.ite (n.add (n.const 1)) (n.const 0))
  exact (r.pair (d.drop (r.add (r.const 1)))).same (fun i => by
    simp only [List.foldl_reverse];exact (marker_formula _).symm)

theorem Ready.takeNat (d : Ready N s l) : Ready N s (fun i => OnlineRTSP.takeNat (l i)) :=
  (d.marker.snd.take d.marker.fst).unLittle.pair (d.marker.snd.drop d.marker.fst)

theorem Ready.takeRat (d : Ready N s l) : Ready N s (fun i => OnlineRTSP.takeRat (l i)) := by
  have u := d.tail.takeNat
  have v := u.snd.takeNat
  have w := ((d.headD (d.const false)).signed u.fst).divInt v.fst.toInt
  apply (w.pair v.snd).same
  intro i
  cases l i with
  | nil => decide +kernel
  | cons => rfl

theorem Ready.significant (d : Ready N s a) :
    Ready N s (fun i => little (a i) (OnlineRTSP.digits (a i))) :=
  (d.zero.ite (d.const [false]) d.binary).same
    (fun i => by simp only [decide_eq_true_eq];exact val_digits ..)

theorem Ready.putNat (d : Ready N s a) : Ready N s (fun i => OnlineRTSP.putNat (a i)) :=
  ((d.significant.copies (d.const true)).append ((d.const false).cons d.significant)).same
    (fun i => by simp only [little_size,OnlineRTSP.putNat])

theorem Ready.putRat (d : Ready N s x) : Ready N s (fun i => OnlineRTSP.putRat (x i)) :=
  d.ratNum.negTest.cons (d.ratNum.natAbs.putNat.append d.ratDen.putNat)

def addMessage (l : Bits) := putRat ((takeRat l).1 + (takeRat (takeRat l).2).1)

theorem add_machine :
    ∃ (vm : Machine) (q : Poly), ∀ (x y : Rat), ∃ t,
      vm.Sends (putRat x ++ putRat y) t (putRat (x+y)) ∧
      t ≤ q.atN (putRat x++putRat y).length := by
  have d : Ready (fun l : Bits => l.length) bitsTree (fun l => l) :=
    Ready.id (a:=fun l : Bits => l)
      ⟨4*Poly.var+1,fun u => (width_bits_nat u).2⟩
  have r : PT (fun l : Bits => l.length) bitsTree (fun l => bitsTree (addMessage l)) :=
    (d.takeRat.fst.ratAdd d.takeRat.snd.takeRat.fst).putRat
  obtain ⟨vm,q,h⟩ := PT.compiled r
  refine ⟨vm,q,fun x y => ?_⟩
  have e := h (putRat x++putRat y)
  have t := takeRat_put y []
  rw [List.append_nil] at t
  simp only [addMessage,takeRat_put,t] at e
  exact e

end OnlineRTSP.Bit
