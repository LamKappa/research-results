import Word3.RankRawLength

/-!
The caller supplies only the current carry pattern in register 0. The
program computes d from the size on the original tape, then the working
offset at which the conversion loop will read the carry word. No program
literal depends on n, the entries or the carry.
-/

namespace Word3.Rank.Raw
open Word3.Ram Word3.Carry DotRam BatchRam FieldRam Scalar ApplyRam
variable {p b κ d n h K s w : ℕ} [hp : Fact p.Prime] {x : Instance} {m : Store}

def digitIndex (n κ b : ℕ) := Nat.log b (4*n^κ)

theorem digit_count (hb : 2 ≤ b) (n κ : ℕ) : Count b (4*n^κ) (digitIndex n κ b) := by
  unfold digitIndex
  refine ⟨?_,Nat.lt_pow_succ_log_self hb _⟩
  by_cases h : 4*n^κ=0
  · exact Or.inl (by rw [h,Nat.log_zero_right])
  exact Or.inr (Nat.pow_log_le_self _ h)

def address (p K : ℕ) [Fact p.Prime] : Compiled (context p K) (fun d => space p d K) 1 :=
  let q := (field p K).size
  let len := (q.mul q).mul (dimension p K)
  let z : Calc (context p K) (fun d => space p d K) :=
    ((Calc.const _ (dest p K)).add len).congr fun _ => by rw [space,length,height,sq];rfl
  z.build 1 le_rfl

def slot (p K : ℕ) [Fact p.Prime] := 17 + (address p K).span

def fullCode (p b κ K : ℕ) [Fact p.Prime] : Code :=
  .seq (saveWidth b κ (slot p K)) <|
    .seq (address p K).code <|
      next (.store 1 (slot p K)) (Raw.program p b κ K)

def fullSpace (p d K N : ℕ) [Fact p.Prime] := max (slot p K + 1) (words p d K N)

def fullTicks (p κ d K N : ℕ) [Fact p.Prime] :=
  17*κ+37*d+194+(scale p K (d+1))^(address p K).exp+ticks p κ (d+1) K N

theorem full_run (hx : Admissible x n κ h) (pat : Pattern d)
    (hb : 2 ≤ b) (hprime : 4*b < p) (hpw : p*p ≤ w) (hmass : 4*n^κ ≤ w)
    (hbits : bits pat ≤ w) (hr : inputWords n ≤ w) (hw : s ≤ w)
    (hs : fullSpace p (d+1) K (total x) ≤ s) (hcap : cap p (d+1) K ≤ w)
    (haddr : (scale p K (d+1))^(address p K).exp ≤ w)
    (hcount : Count b (4*n^κ) d) (hm : m 0 = ↑(bits pat)) :
    ∃ out t, Run (x.tape n) (inputWords n) s w (fullCode p b κ K) m out t ∧
      t ≤ fullTicks p κ d K (total x) ∧
      Evaluated p K (d+1) x (allVectors p b (n^κ) x pat) out ∧
      MatrixData out (dest p K)
        (fun j : Fin (height p (d+1) K) => wordVector p (d+1) K (atRow p (d+1) K j.val)) ∧
      ∀ i, fullSpace p (d+1) K (total x) ≤ i → out i = m i := by
  let S := space p (d+1) K
  let tmp := slot p K
  have htmp : 17 ≤ tmp := Nat.le_add_right _ _
  have hts : tmp < s := (le_max_left _ _).trans hs
  have hws : words p (d+1) K (total x) ≤ s := (le_max_right _ _).trans hs
  have hzs : S < s := by
    unfold words output source at hws
    unfold S
    omega
  have hpos : 0 < height p (d+1) K := Nat.pow_pos (Nat.pow_pos hp.out.pos)
  have hdD : d+1 ≤ S := (Nat.le_mul_of_pos_left _ hpos).trans (Nat.le_add_left _ _)
  have ht₀ : (m 0).natAbs ≤ w := by rw [hm,Int.natAbs_natCast];exact hbits
  have hbw : b ≤ w := by have := prime_width hpw;omega
  obtain ⟨u,ru,hu,hc,fu⟩ := saveWidth_run (m := m) x hw htmp hts hb hbw (by omega) hmass
    hr hcount ht₀
  have htmp' : 1 + (address p K).span ≤ tmp := by unfold tmp slot;omega
  obtain ⟨v,t,rv,ht,hpres,hval⟩ :=
    (address p K).run (d+1) u (x.tape n) (inputWords n) tmp w hu htmp' haddr
  change t ≤ (scale p K (d+1))^(address p K).exp at ht
  change v 1 = ↑S at hval
  have hv : v tmp = ↑(bits pat) := (rv.outside le_rfl).trans (hc.trans hm)
  let z := set v S (bits pat)
  have rstore : Run (x.tape n) (inputWords n) s w (.atom (.store 1 tmp)) v z 16 := by
    have r' := atom_value (m := v) (I := x.tape n) (r := inputWords n) (s := s) (w := w)
      (i := .store 1 tmp) (z := ↑(bits pat)) (by simp [Instr.access,hval];omega)
      hv (by rw [Int.natAbs_natCast];exact hbits)
    simpa only [Instr.dest,hval,Int.toNat_natCast] using r'
  have hz : z 0 = ↑(d+1) := (set_ne _ _ (by omega)).trans ((hpres 0 (by decide)).trans hu)
  obtain ⟨out,t',run',ht',he,hmat,hframe⟩ :=
    Raw.run hx pat hb hprime hpw hmass hbits hr hw hws hcap hz (set_same _ _ _)
  refine ⟨_,_,.seq ru (.seq (more_memory rv hts.le) (.seq rstore run')),?_,he,hmat,?_⟩
  · unfold fullTicks
    omega
  intro i hi
  have hi' : tmp < i := (le_max_left _ _).trans hi
  have hi'' : words p (d+1) K (total x) ≤ i := (le_max_right _ _).trans hi
  have hne : i ≠ S := by unfold words output source at hi'';unfold S;omega
  exact (hframe i hi'').trans ((set_ne _ _ hne).trans ((rv.outside hi'.le).trans (fu i hi')))

end Word3.Rank.Raw
