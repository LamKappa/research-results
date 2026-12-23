import Candidate.FiniteArea
import Candidate.IntegerRound
namespace OnlineRTSP.Deterministic

inductive Slot where
  | old (i : Index)
  | live (i : Index)
  | held (i : Index)

def slots : List Slot := universe4.map Slot.old ++ universe4.map Slot.live ++ universe4.map Slot.held

def Slot.read (p : Cash) : Slot → Rat
  | .old i => p.old i
  | .live i => p.live i
  | .held i => p.reserve i

theorem slots_cover {p : Cash} {Z : Rat} (h : ∀ a ∈ slots, Slot.read p a ≤ Z) :
    p.each (· ≤ Z) := by
  refine ⟨fun i => h (.old i) ?_,fun i => h (.live i) ?_,fun i => h (.held i) ?_⟩
  · exact List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inl (List.mem_map.mpr ⟨i,all4 i,rfl⟩))))
  · exact List.mem_append.mpr (.inl (List.mem_append.mpr
      (.inr (List.mem_map.mpr ⟨i,all4 i,rfl⟩))))
  · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨i,all4 i,rfl⟩))

inductive Probe where
  | corner (v : Status)
  | ray (u : Ray)
  | price (a : Slot)

def Probe.exact (b : Bill) : Probe → Rat
  | .corner v => b.form.value v
  | .ray r => Ray.test b.form r
  | .price a => Slot.read b.prices a

def Probe.upper (B : Rat) (a : Fee) : Probe → Rat
  | .corner v => scalarUpper (up16 a.line (atStatus B v))
  | .ray r => scalarUpper (up16 a.line r.raw)
  | .price k => Slot.read a.price k

theorem probe_upper (B : Rat) (a : Fee) (p : Probe) :
    p.exact (a.asBill B) ≤ p.upper B a := by
  cases p with
  | corner v => simp only [Probe.exact,Fee.asBill,normalizes];exact upper_dot ..
  | ray r => simp only [Probe.exact,Fee.asBill,test_exact];exact upper_dot ..
  | price _ => exact Rat.le_refl

theorem probe_zero (p : Probe) : p.exact .empty = 0 := by
  cases p with
  | corner v => simp only [Probe.exact,Bill.empty,Form.value,dot];grind
  | ray r => cases r <;> simp only [Probe.exact,Bill.empty,Ray.test] <;> grind
  | price k => cases k <;> rfl

theorem probe_add (p : Probe) (u v : Bill) (t : Rat) :
    p.exact (Bill.combine t u v) = t*p.exact u + p.exact v := by
  cases p with
  | corner s =>
    have d (a b c : Point) : dot (fun i => t*a i + b i) c = t*dot a c+dot b c := by
      unfold dot;grind
    simp only [Probe.exact,Bill.combine,Form.value,d];grind
  | ray r => cases r <;> simp only [Probe.exact,Bill.combine,Ray.test] <;> grind
  | price k => cases k <;> rfl

def peakFrom (x : Rat) : List Rat → Rat
  | [] => x
  | v::vs => max v (peakFrom x vs)

def largest : List Rat → Rat
  | [] => 0
  | x::xs => peakFrom x xs

theorem peak_spec (x : Rat) (xs : List Rat) :
    x ≤ peakFrom x xs ∧ ∀ t ∈ xs, t ≤ peakFrom x xs := by
  induction xs with
  | nil => exact ⟨Rat.le_refl,by simp⟩
  | cons a l ih =>
    have v := ih.1
    rw [peakFrom]
    refine ⟨by grind,?_⟩
    intro t m
    rcases List.mem_cons.mp m with rfl|m
    · grind
    · have := ih.2 t m;grind

theorem largest_member {l : List Rat} {x : Rat} (m : x ∈ l) : x ≤ largest l := by
  cases l with
  | nil => contradiction
  | cons a b =>
    rcases List.mem_cons.mp m with rfl|m
    · exact (peak_spec _ _).1
    · exact (peak_spec _ _).2 _ m

def payments (B : Rat) (r : Request) (o : List Nat) (rows : List Nat) (p : Probe) :=
  sumOn rows (fun w => (coef w:Rat)*largest
    (((translate r w).forms o).map (fun a => p.upper B a)))

theorem weighted_upper {B : Rat} {r : Request} {o : List Nat} {rows : List Nat}
    {b : Bill} (h : Weighted (rows.map fun w =>
      feeTerm B (coef w:Rat) ((translate r w).forms o)) b)
    (p : Probe) : p.exact b ≤ payments B r o rows p := by
  induction rows generalizing b with
  | nil =>
    rw [List.map_nil] at h
    cases h
    rw [probe_zero]
    exact Rat.le_refl
  | cons w ws ih =>
    rw [List.map_cons] at h
    cases h with
    | cons hh tail =>
      obtain ⟨a,m,rfl⟩ := hh
      have r0 : p.exact (a.asBill B) ≤ largest (((translate r w).forms o).map
          (fun f => p.upper B f)) :=
        Rat.le_trans (probe_upper B a p) (largest_member (List.mem_map.mpr ⟨a,m,rfl⟩))
      have b0 := Rat.mul_le_mul_of_nonneg_left r0 (Rat.natCast_nonneg (a:=coef w))
      rw [probe_add]
      exact Rat.le_trans (Rat.add_le_add_right.mpr b0) (Rat.add_le_add_left.mpr (ih tail))

end OnlineRTSP.Deterministic
