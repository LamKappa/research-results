import Candidate.Offline2087.Assembled
import Candidate.Offline2087.ColorCode
/-! Splitting a color at the three window starts. Empty pieces are retained
for uniform indexing. Their label is the band of their actual left endpoint. -/
namespace Offline2087.Pieces
open OnlineRTSP OnlineRTSP.Network Offer
open Tail (t₀ t₁ t₂ d)
def band (x : Rat) := if x<t₀ then 0 else if x<t₁ then 1 else if x<t₂ then 2 else 3
def start (x y t : Rat) := max x (min t y)
def section4 (i : Nat) (x y : Rat) : Slot := ⟨i,band x,x,y-x⟩
def pieces (i : Nat) (x r : Rat) :=
  let a := start x (x+r) t₀
  let b := start x (x+r) t₁
  let c := start x (x+r) t₂
  [section4 (4*i) x a,section4 (4*i+1) a b,section4 (4*i+2) b c,section4 (4*i+3) c (x+r)]
def left (i : Nat) := if i=0 then 0 else if i=1 then t₀ else if i=2 then t₁ else t₂
def right (i : Nat) := if i=0 then t₀ else if i=1 then t₁ else if i=2 then t₂ else 1
structure Clean (s : Slot) : Prop where
  nn : 0 ≤ s.amount
  lo : 0 ≤ s.clock
  hi : s.clock+s.amount ≤ 1
  tagged : s.tag ≤ 3
  first : left s.tag ≤ s.clock
  last : s.clock+s.amount ≤ right s.tag

theorem order : 0<t₀ ∧ t₀<t₁ ∧ t₁<t₂ ∧ t₂<d ∧ d<1 := by decide +kernel
theorem band_range (x : Rat) : band x ≤ 3 := by unfold band;split <;> grind
theorem Clean.phase {s : Slot} (u : Clean s) {h : Rat}
    (g : 36/25<h) (w : h≤3/2) : Phase s.tag h s.clock := by
  have a := u.first
  have b := u.last
  have c := u.nn
  have z := order
  refine ⟨g,w,u.lo,?_,?_,?_⟩
  · intro e;rw [e] at b;change _≤t₀ at b;grind
  · rintro (e|e) <;> rw [e] at a b
    · change t₀≤_ at a;change _≤t₁ at b;grind
    · change t₁≤_ at a;change _≤t₂ at b;grind
  · intro e;rw [e] at a;change t₂≤_ at a;grind

theorem one {x y : Rat} (i : Nat) (a : 0≤x) (b : x≤y) (e : y≤1)
    (s : x<t₀ → y≤t₀) (t : x<t₁ → y≤t₁) (u : x<t₂ → y≤t₂) :
    Clean (section4 i x y) := by
  have o := order
  refine ⟨show 0≤y-x by grind,a,show x+(y-x)≤1 by grind,band_range _,?_,?_⟩
  · change left (band x) ≤ x
    unfold band;split
    · exact a
    · split
      · change t₀ ≤ x;grind
      · split
        · change t₁ ≤ x;grind
        · change t₂ ≤ x;grind
  · change x+(y-x) ≤ right (band x)
    unfold band;split
    · change _≤t₀;grind
    · split
      · change _≤t₁;grind
      · split
        · change _≤t₂;grind
        · change _≤(1:Rat);grind

theorem good {x r : Rat} (i : Nat) (a : 0≤x) (b : 0≤r) (e : x+r≤1)
    (s : Slot) (v : s ∈ pieces i x r) :
    Clean s ∧ x ≤ s.clock ∧ s.clock+s.amount ≤ x+r ∧ 4*i≤s.number ∧ s.number<4*i+4 := by
  have o := order
  simp only [pieces,List.mem_cons,List.not_mem_nil,or_false] at v
  rcases v with rfl|rfl|rfl|rfl <;>
    refine ⟨one _ ?_ ?_ ?_ ?_ ?_ ?_,?_,?_,?_,?_⟩ <;>
      (try simp only [section4,start]) <;> grind

theorem advance {x r : Rat} (i : Nat) (b : 0≤r)
    {l : List Slot} (k : covers (x+r) l) : covers x (pieces i x r++l) := by
  have o := order
  simp only [pieces,List.cons_append,List.nil_append,covers,section4]
  have cancel (a b : Rat) : a+(b-a)=b := by grind
  simp only [cancel]
  unfold start;grind

theorem spent (i : Nat) (x r : Rat) : sumOn (pieces i x r) Slot.amount=r := by
  simp only [pieces,section4,sumOn];grind

theorem sorted (i : Nat) (x r : Rat) :
    (pieces i x r).Pairwise (fun s t => s.number<t.number) := by
  simp [pieces,List.pairwise_cons,section4] <;> omega
end Offline2087.Pieces
