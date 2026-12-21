import Word3.RankBinInput

/-! Reduce an exact C histogram on the actual RAM. The fixed code contains
the determinant terms for every possible projected target, and branches
on the supplied target code before evaluating the products of frequencies.
One table row consists of that code and then all source-type pair counts.
-/

namespace Word3.Rank.CellRam
open Word3.Ram DotRam Packed Terms
variable {p k s w H b c : ℕ} [Fact p.Prime] {m : Store}

abbrev Target (p k : ℕ) := Dig p (k+k)

def choices (p k : ℕ) := p^(k+k)
def pairs (p k : ℕ) := choices p k * choices p k
def stride (p k : ℕ) := 1+pairs p k
def off (key : PairType p k) := 1 + (pack key.1 * choices p k + pack key.2)

theorem off_bound (key : PairType p k) : off key < stride p k :=
  Nat.add_lt_add_left (Partition.joint_bound (pack_lt key.1) (pack_lt key.2)) _

theorem off_injective (p k : ℕ) [Fact p.Prime] : Function.Injective (off (p := p) (k := k)) := by
  intro y z he
  have h := (Partition.joint_unique (pack_lt y.2) (pack_lt z.2)).mp
    (Nat.add_left_cancel (show 1+(pack y.1*p^(k+k)+pack y.2) =
      1+(pack z.1*p^(k+k)+pack z.2) from he))
  exact Prod.ext ((BinData.encoded_iff _ _).mp h.1) ((BinData.encoded_iff _ _).mp h.2)

def pay (target : Target p k) (ts : Fin k → PairType p k) := detBit (cMatrix target ts)
def reduce (target : Target p k) := sumCode off (chosen (pairEnum p k) (pay target))
def probe (t : ℕ) : Code :=
  Raw.next (.load 42 40) <| Raw.next (.const 43 t) <| .atom (.bin 44 .eq 42 43)

def dispatch : List (Target p k) → Code
  | [] => .skip
  | a::l => .seq (probe (pack a)) (.test 44 (dispatch l) (reduce a))

def budget (p k H : ℕ) := (pairs p k)^k * H^k
def price (p k n : ℕ) := n*54+(pairs p k)^k*(k*68+34)+1

theorem pay_le (target : Target p k) (ts : Fin k → PairType p k) : pay target ts ≤ 1 := by
  unfold pay detBit
  split <;> omega

theorem histogram_le (target : Target p k) (count : PairType p k → ℕ) (hc : ∀ t, count t ≤ H) :
    fromHistogram count (pay target) ≤ budget p k H := by
  rw [← value_eq (pairEnum _ _) count _ (pay_le target)]
  have hl := chosen_le (pairEnum _ _) (pay target)
  rw [pair_type_count] at hl
  exact (value_le count hc _).trans (Nat.mul_le_mul_right _ hl)

theorem probe_run (I : Store) (r : ℕ) (_hs : s ≤ w)
    (hb : 45 ≤ b) (hb' : b < s) (hslot : m 40 = b)
    (x y : Target p k) (hsize : choices p k ≤ w) (hval : m b = pack x) :
    ∃ out, Run I r s w (probe (pack y)) m out 50 ∧
      keep 42 m out ∧ (out 44 ≠ 0 ↔ x = y) := by
  let u := set m 42 (pack x)
  let v := set u 43 (pack y)
  let bit := if pack x = pack y then (1:ℤ) else 0
  let z := set v 44 bit
  have hx : pack x < choices p k := pack_lt _
  have hy : pack y < choices p k := pack_lt _
  have r₁ : Run I r s w (.atom (.load 42 40)) m u 16 :=
    atom_value (i := .load 42 40) (z := ↑(pack x)) (by simp [Instr.access,hslot];omega)
      (by rw [Instr.value,hslot,Int.toNat_natCast,hval])
      (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.const 43 (pack y))) u v 16 :=
    atom_value (i := .const 43 (pack y)) (z := ↑(pack y)) (by simp [Instr.access];omega)
      rfl (by rw [Int.natAbs_natCast];omega)
  have r₃ : Run I r s w (.atom (.bin 44 .eq 42 43)) v z 16 :=
    atom_value (i := .bin 44 .eq 42 43) (z := bit) (by simp [Instr.access];omega)
      (by simp [Instr.value,Op.eval,v,u,Ram.set,bit])
      (by unfold bit;split <;> simp;omega)
  refine ⟨z,.seq r₁ (.seq r₂ r₃),fun i hi => (set_ne _ _ (by omega)).trans
    ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))),?_⟩
  simp [z,bit,BinData.encoded_iff]

theorem dispatch_run (I : Store) (r : ℕ) (hs : s ≤ w)
    (target : Target p k) (count : PairType p k → ℕ)
    (h : Input m s b H off count) (hb : 45 ≤ b) (hb' : b < s)
    (ht : m b = ↑(pack target)) (hc : m 41 = c)
    (hsize : choices p k ≤ w) (hH : 1 ≤ H) (hv : H ≤ w)
    (hpow : H^k ≤ w) (hw : c+budget p k H ≤ w)
    (l : List (Target p k)) (hl : target ∈ l) :
    ∃ out t, Run I r s w (dispatch l) m out t ∧ t ≤ price p k l.length ∧
      keep 41 m out ∧ out 41 = ↑(c + fromHistogram count (pay target)) := by
  induction l generalizing m with
  | nil => simp at hl
  | cons a l ih =>
    obtain ⟨u,rr,hpr,he⟩ := probe_run I r hs hb hb' h.base target a hsize ht
    have h' := h.move hpr.weaken
    have h₄₁ := (hpr 41 (by decide)).trans hc
    by_cases ha : target = a
    · subst a
      have hlen := chosen_le (pairEnum p k) (pay target)
      rw [pair_type_count] at hlen
      have he' : (chosen (pairEnum p k) (pay target)).length ≤ (pairs p k)^k := hlen
      obtain ⟨out,run,keep',hval⟩ := sum_run I r hs h' (chosen (pairEnum p k) (pay target))
        hH hv hpow h₄₁ ((Nat.add_le_add_left (Nat.mul_le_mul_right (H^k) hlen) c).trans hw)
      have branch : Run I r s w (.test 44 (dispatch l) (reduce target)) u out
          ((chosen (pairEnum p k) (pay target)).length*(k*68+34)+1+3) :=
        .test (by omega) (by rw [ite_eq_right (he.mpr rfl)];exact run)
      rw [value_eq _ _ _ (pay_le target)] at hval
      refine ⟨_,_,.seq rr branch,?_,hpr.weaken.chain keep',hval⟩
      have hmul := Nat.mul_le_mul_right (k*68+34) he'
      rw [price,List.length_cons]
      omega
    · have h₀ : u 44 = 0 := by_contra fun hn => ha (he.mp hn)
      have hmem : target ∈ l := (List.mem_cons.mp hl).resolve_left ha
      obtain ⟨out,t,run,hcost,keep',hval⟩ := ih h' ((hpr _ (by omega)).trans ht) h₄₁ hmem
      have branch : Run I r s w (.test 44 (dispatch l) (reduce a)) u out (t+3) :=
        .test (by omega) (by rw [ite_eq_left h₀];exact run)
      refine ⟨_,_,.seq rr branch,?_,hpr.weaken.chain keep',hval⟩
      unfold price at *
      rw [List.length_cons]
      omega

end Word3.Rank.CellRam
