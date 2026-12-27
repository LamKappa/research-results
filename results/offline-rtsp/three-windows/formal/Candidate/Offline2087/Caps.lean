import Candidate.Offline2087.Payout
import Candidate.Offline2087.UnitBound
namespace Offline2087.Offer.Flow
open OnlineRTSP OnlineRTSP.Network Payment Price Quota
open Tail (a t₀ t₁ t₂ d p q)

def third (j : Nat) := if j=2 then p else 0
def lengthOf (j : Nat) := 2*(q*time j+third j*t₀)
theorem base_windows : lengthOf 0=t₁-t₀ ∧ lengthOf 1=t₂-t₁ ∧ lengthOf 2=d-t₂ := by
  decide +kernel

theorem third_nn (j : Nat) : 0 ≤ third j := by unfold third;split <;> decide +kernel
theorem rate_eq {j : Nat} (u : j<3) (X : Vector3) :
    Window.hitRate X j=q*X j+third j*X 0 := by
  match j with
  | 0 | 1 => simp [third,Window.hitRate,Rat.zero_mul,Rat.add_zero]
  | 2 => rfl
  | _+3 => omega

theorem rate_ok (j : Nat) (u : j<3) (X : Column) :
    0 ≤ Window.hitRate (values X) j ∧ Window.hitRate (values X) j ≤ 1 ∧
      Window.hitRate (values X) j ≤ q+third j := by
  rw [rate_eq u]
  have c : q+third j ≤ 1 := by unfold third;split <;> decide +kernel
  have a := value_unit X j
  have b := value_unit X 0
  have g : 0≤q := by decide +kernel
  have s := third_nn j
  have := Rat.mul_le_mul_of_nonneg_left b.2 s
  have := Rat.mul_le_mul_of_nonneg_left a.2 g
  exact ⟨Rat.add_nonneg (Rat.mul_nonneg g a.1) (Rat.mul_nonneg s b.1),by grind,by grind⟩

variable {V : Type}
def bank (f : Flow V) (tree : Graph V) (j : Nat) :=
  scale q (f.sooner j) ++ scale (third j) (f.sooner 0) ++ scale (2*(q+third j)) (buy tree)
def due (D P : Rat) (j : Nat) := lengthOf j+4*(q+third j)*P+14*D

theorem totals (D P : Rat) :
    t₀+(a-d)+(due D P 0+due D P 1+due D P 2)=a+4*(3*q+p)*P+42*D := by
  unfold due
  rw [base_windows.1,base_windows.2.1,base_windows.2.2]
  rw [show third 0=0 by decide +kernel,show third 1=0 by decide +kernel,
    show third 2=p by decide +kernel]
  grind

variable {f : Flow V} {j : Nat} {tree : Graph V} {root : V}

theorem Data.reserve (u : f.Data) (tree : Graph V) (k : j<3) :
    funded (f.bank tree j) := by
  have h : 0 ≤ q := by decide +kernel
  exact append_funded (append_funded
    (scale_funded (issue_funded (u.cuts j k).en) h)
    (scale_funded (issue_funded (u.cuts 0 (by decide)).en) (third_nn j)))
    (scale_funded (buy_funded _) (by have := third_nn j;grind))

theorem Data.price_bank (u : f.Data) (tree : Graph V) (k : j<3)
    {d : Space V} (metric : f.w=fare d) (D : Rat) :
    2*price d (f.bank tree j)+14*D ≤ due D (sumOn tree (fare d)) j := by
  have a := Rat.mul_le_mul_of_nonneg_left (u.sooner_pay j k) (show 0≤q by decide +kernel)
  have b := Rat.mul_le_mul_of_nonneg_left (u.sooner_pay 0 (by decide)) (third_nn j)
  simp only [bank,append_price,scale_price,buy_price,sooner,issue_price,←metric,due,lengthOf]
  change third j*pay _ _ f.w ≤ third j*t₀ at b
  grind

theorem tree_cross (t : Covers f.ports [f.r] tree) (home : root ∈ f.ports)
    {S : V → Bool} (atRoot : S root=false) (meets : ∃ v ∈ f.ports, S v=true) :
    1 ≤ Payment.mass S (buy tree) := by
  suffices ∃ e ∈ tree, Payment.crosses S e=true by
    obtain ⟨e,m,p⟩ := this
    exact crosses_paid m p
  obtain ⟨x,m,p⟩ := meets
  apply Classical.byContradiction;intro k
  have h (a b : V) (e : (a,b) ∈ tree) : S a=S b := by
    have d := fun u => k ⟨(a,b),e,u⟩
    unfold Payment.crosses at d;dsimp only at d;cases k : S a <;> cases g : S b <;> simp [k,g] at d ⊢
  by_cases y : S f.r=true
  · have c := t S (fun _ q => by obtain rfl := List.mem_singleton.mp q;exact y)
      (fun e m => h _ _ m) _ home
    rw [atRoot] at c;contradiction
  · have c := t (fun v => !(S v)) (fun _ q => by obtain rfl := List.mem_singleton.mp q;grind)
      (fun e k => by dsimp only;rw [h _ _ k]) _ m
    rw [p] at c;contradiction

theorem Data.window_cuts (u : f.Data) (k : j<3)
    (t : Covers f.ports [f.r] tree) (home : root ∈ f.ports) :
    RootCuts f.vs root (f.bank tree j) (fun v => Window.hitRate (values (f.Y v)) j) := by
  refine ⟨u.reserve tree k,fun v _ =>
    ⟨(rate_ok j k _).1,(rate_ok j k _).2.1⟩,?_⟩
  intro S n v m y
  simp only [bank,append_mass,scale_mass]
  have h : 0 ≤ q := by decide +kernel
  have w := third_nn j
  by_cases contains : ∃ x ∈ f.ports, S x=true
  · have a := Rat.mul_nonneg h (mass_nn S (issue_funded (u.cuts j k).en))
    have b := Rat.mul_nonneg w (mass_nn S (issue_funded (u.cuts 0 (by decide)).en))
    have c := Rat.mul_le_mul_of_nonneg_left (tree_cross t home n contains) (Rat.add_nonneg h w)
    have z := (rate_ok j k (f.Y v)).2.2
    unfold sooner
    grind
  · have f₀ (x) (p : x ∈ f.ports) : S x=false := by
      have a := fun w => contains ⟨x,p,w⟩;grind
    have a := Rat.mul_le_mul_of_nonneg_left ((u.cuts j k).cross S f₀ _ m y).1 h
    have b := Rat.mul_le_mul_of_nonneg_left
      ((u.cuts 0 (by decide)).cross S f₀ _ m y).1 w
    have c := Rat.mul_nonneg (Rat.add_nonneg h w) (mass_nn S (buy_funded tree))
    rw [rate_eq k]
    simp only [sooner,issue_mass,values]
    grind

end Offline2087.Offer.Flow
