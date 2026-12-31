import DD.Budget.Commute
import DD.Quad.End
import DD.Triple
/-! All marked indicators at an opening height carry their original
joint clock law. The monetary operator is linear in the height slice. -/
namespace DD.Early
open Finset Clock Budget Price
noncomputable section
variable {V ι : Type} [DecidableEq V]

structure Event (X : Finset V) (f : Finset V → ℝ) : Prop where
  down : Antitone f
  off : ∀ S, Disjoint X S → f S = 1
  bounds : ∀ S, 0 ≤ f S ∧ f S ≤ 1

theorem Event.clear {X B : Finset V} (h : B ⊆ X) : Event X (Clock.clear B) :=
  ⟨clear_anti B,fun _ k => ite_eq_left (k.mono_left h),
    fun _ => by unfold Clock.clear;split <;> norm_num⟩

def premium (A : World V ι) (i j : V) : (Finset V → ℝ) →ₗ[ℝ] ℝ :=
  Functional A.first (Clock.clear {i,j}) - A.total (timed (fun t => (q t)^2))

def gain (A : World V ι) (i j : V) (f : Finset V → ℝ) (l : ℝ) :=
    A.mean l (fun S => Clock.clear {i,j} S * f S) - (q l)^2*A.mean l f

@[fun_prop] theorem gain_cont (A : World V ι) (i j : V) (f : Finset V → ℝ) :
    Continuous (gain A i j f) := by unfold gain;fun_prop

theorem premium_eq (A : World V ι) (i j : V) (f : Finset V → ℝ) :
    premium A i j f = Budget.early (gain A i j f) := by
  unfold gain
  rw [Lin.sub];rfl

theorem prem_dep (A : World V ι) (i j : V) : Depends A.U.powerset (premium A i j) := by
  intro f g e
  rw [premium_eq,premium_eq]
  apply early_ext
  intro t _
  have z (S) (hs : S ⊆ A.U) := e S (mem_powerset.mpr hs)
  rw [gain,gain,A.cut z]
  have eq := A.cut (t:=t) (f:=fun S => clear {i,j} S*f S)
    (g:=fun S => clear {i,j} S*g S) (fun S hs => by rw [z S hs])
  rw [eq]

variable {A : World V ι} {i j : V} {X : Finset V} {f : Finset V → ℝ}

namespace Event
theorem unit (h : Event X f) (A : World V ι) {t} (nt : 0 ≤ t) :
    0 ≤ A.mean t f ∧ A.mean t f ≤ 1 := by
  refine ⟨A.nn nt fun S _ => (h.bounds S).1,?_⟩
  rw [←A.const t 1]
  exact A.lower nt fun S _ => (h.bounds S).2

theorem cap (h : Event X f) (A : World V ι) (i j : V) {t} (nt : 0 ≤ t) :
    gain A i j f t ≤ 1 := by
  apply (sub_le_self _ (mul_nonneg (sq_nonneg _) (h.unit A nt).1)).trans
  rw [←A.const t 1]
  apply A.lower nt
  intro S _
  unfold Clock.clear;split
  · simpa only [one_mul] using (h.bounds S).2
  · simp

theorem upper (h : Event X f) (A : World V ι) (i j : V) :
    premium A i j f ≤ Price.cut := by
  have z : Budget.early (fun _ => 1) = Price.cut := by
    rw [early_price (rectangle _ _ 1)];ring
  rw [premium_eq,←z]
  exact Budget.compare (gain_cont ..) continuous_const (fun _ nt => h.cap A _ _ nt.1.le)

theorem basic (h : Event X f) (s : X ⊆ A.U) (l : 69/50 ≤ A.μ X) (a : i ∈ X) (b : j ∈ X) :
    4/3*Δ (A.μ X) ≤ premium A i j f := by
  rw [premium_eq]
  apply (Four.base_credit l).trans
  have val := (G_formula (by norm_num : (0:ℝ)<2)).scale (Four.deficit (A.μ X))
  rw [← early_price val]
  exact Budget.compare (by fun_prop) (gain_cont ..) fun _ t =>
    Four.common_open A.rates s a b t.1.le f h.down h.off (h.unit _ t.1.le)
end Event

theorem four_integrate {f : ℝ → ℝ} {u B : ℝ} (h : Four.Earn f u)
    (b : ∀ t, dawn t → f t ≤ B) : u ≤ Budget.early f := by
  obtain ⟨g,x,a,e,h⟩ := h
  refine e.trans ?_
  rw [←early_price a,←sub_nonneg,←map_sub]
  exact am.positive ((rectangle _ _ B).sub a) fun t ht =>
    ⟨sub_nonneg.mpr (h t ht.1.le ht.2.le),sub_le_sub_right (b t ht) _⟩

theorem pair_and {i j : V} (Y : Finset V) :
    (fun S => clear {i,j} S * clear Y S) = clear ({i,j} ∪ Y) := by
  funext S
  simp only [clear,disjoint_union_left];split_ifs <;> simp_all

theorem triple {k : V} (s : X ⊆ A.U) (l : 69/50 ≤ A.μ X)
    (a : i ∈ X) (b : j ∈ X) (c : k ∈ X) :
    triplePay (A.μ X) (three A.J A.G A.x i j k) ≤ premium A i j (clear {k}) := by
  obtain ⟨r,val,lb⟩ := triple_main A.rates s l a b c
  refine lb.trans_eq ?_
  rw [← early_price val,premium_eq]
  apply early_ext
  intro t _
  rw [gain,pair_and (i:=i) (j:=j),show ({i,j} ∪ {k} : Finset V) = {i,j,k} by ext;simp]
  have y : A.mean t (clear {k}) = q t := Four.single_clear A.rates.toCover (s c) t
  rw [y]
  change A.mean t (clear {i,j,k}) - q t^3 = _
  ring
end
end DD.Early
