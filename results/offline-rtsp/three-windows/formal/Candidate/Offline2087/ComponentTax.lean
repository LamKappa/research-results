import Candidate.Offline2087.Columns
import Candidate.CutBound
import Candidate.Optimum

/-! §6.1. A finite version of the Kruskal integral. It suffices to
certify endpoint payments on every partition used by rooted Kruskal. -/
namespace Offline2087.Tax
open OnlineRTSP OnlineRTSP.Network Price
variable {V : Type}

def portFee (E L : Edge V → Rat) (u v : V → Rat) (e : Edge V) (a : V) :=
  (E e*u a + L e*v a)/2
def edgeFee (E L : Edge V → Rat) (u v : V → Rat) (e : Edge V) :=
  portFee E L u v e e.1+portFee E L u v e e.2
def fromSide (S : V → Bool) (E L : Edge V → Rat) (u v : V → Rat) (e : Edge V) :=
  if S e.1 = S e.2 then 0 else portFee E L u v e (if S e.1 then e.1 else e.2)

theorem highest (l : List V) (p : V → Rat) (ne : ∃ x, x ∈ l) :
    ∃ a ∈ l, ∀ b ∈ l, p b ≤ p a := by
  obtain ⟨x,m⟩ := ne
  let w := fun x => -p x
  have h : cheapest w x l ∈ l := by
    rcases List.mem_cons.mp (cheapest_mem w x l) with e|g
    · rw [e];exact m
    · exact g
  refine ⟨_,h,fun b t => ?_⟩
  have z := cheapest_le w x l (.tail _ t)
  unfold w at z;grind

def EU (X : V → Location) (j : Nat) (a : V) := -(X a).early j
def LU (X : V → Location) (j : Nat) (a : V) := -(X a).late j
def toll (j : Nat) := -taxAt j
theorem toll_positive {j : Nat} (p : j<3) : 0 < toll j := by
  match j with
  | 0 | 1 | 2 => decide +kernel
  | _+3 => omega

theorem eu_nn (X : V → Location) {j : Nat} (p : j<3) (a : V) : 0 ≤ EU X j a := by
  have := (charge_column _ p (X a) (X a)).1;unfold EU;grind
theorem lu_nn (X : V → Location) {j : Nat} (p : j<3) (a : V) : 0 ≤ LU X j a := by
  have := (charge_column _ p (X a) (X a)).2.1;unfold LU;grind

structure Data (vs roots : List V) (l : Graph V) (E L : Edge V → Rat)
    (X : V → Location) : Prop where
  loc : Local vs l
  en : ∀ e ∈ l, 0 ≤ E e
  ln : ∀ e ∈ l, 0 ≤ L e
  cross : ∀ S : V → Bool, (∀ a ∈ roots, S a=false) →
    ∀ a ∈ vs, S a=true →
    (X a).value ≤ boundary l E S / 2 ∧ 1-(X a).value ≤ boundary l L S / 2

variable {vs roots : List V} {l : Graph V} {E L : Edge V → Rat} {X : V → Location} {j : Nat}

theorem class_toll (d : Data vs roots l E L X) (hj : j<3)
    (S : V → Bool) (none : ∀ a ∈ roots, S a=false) (ne : ∃ a ∈ vs, S a=true) :
    toll j ≤ sumOn l (fromSide S E L (EU X j) (LU X j)) := by
  have live : ∃ a, a ∈ vs.filter S := by
    obtain ⟨a,t,w⟩ := ne
    exact ⟨a,List.mem_filter.mpr ⟨t,w⟩⟩
  obtain ⟨x,xm,xl⟩ := highest (vs.filter S) (fun a => -EU X j a) live
  obtain ⟨y,ym,yl⟩ := highest (vs.filter S) (fun a => -LU X j a) live
  obtain ⟨xm',xv⟩ := List.mem_filter.mp xm
  obtain ⟨ym',yv⟩ := List.mem_filter.mp ym
  have a := d.cross S none x xm' xv
  have b := d.cross S none y ym' yv
  have c := (charge_column _ hj (X x) (X y)).2.2.2
  have u := Rat.mul_le_mul_of_nonneg_right (show max (X x).value (X y).value ≤
    boundary l E S / 2 by grind) (eu_nn X hj x)
  have v := Rat.mul_le_mul_of_nonneg_right (show 1-min (X x).value (X y).value ≤
    boundary l L S / 2 by grind) (lu_nn X hj y)
  have h : toll j ≤ boundary l E S * (EU X j x/2) + boundary l L S * (LU X j y/2) := by
    unfold toll EU LU at *
    grind
  apply Rat.le_trans h
  unfold boundary
  rw [←sum_scale,←sum_scale,←sumOn_add]
  apply sumOn_mono
  intro e m
  unfold fromSide edgeCut
  by_cases eq : S e.1=S e.2
  · simp [eq,Rat.add_zero]
  · rw [ite_eq_right eq,ite_eq_right eq,ite_eq_right eq]
    let z := if S e.1 then e.1 else e.2
    have zmem : z ∈ vs.filter S := by
      have r := d.loc e m
      apply List.mem_filter.mpr
      unfold z
      split <;> grind [Within]
    have pa := xl z zmem
    have pb := yl z zmem
    have e' := Rat.mul_le_mul_of_nonneg_left (show EU X j x ≤ EU X j z by grind) (d.en e m)
    have l' := Rat.mul_le_mul_of_nonneg_left (show LU X j y ≤ LU X j z by grind) (d.ln e m)
    change _ ≤ portFee E L (EU X j) (LU X j) e z
    unfold portFee;grind

end Offline2087.Tax
