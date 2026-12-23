import StaticCore.Masks
namespace OnlineRTSP.Join
open Network

variable {V E : Type}

/-- The edge names remain fixed through vertex contractions. Distinct
    names can connect the same pair. Terminal multiplicity is mod two. -/
structure Instance (V E : Type) where
  ends : E → Edge V
  target : List V

def cross (p : Instance V E) (c : Mask V) (e : E) :=
  c (p.ends e).1 ^^ c (p.ends e).2

def rhs (p : Instance V E) (c : Mask V) := toggle p.target c

def left (p : Instance V E) (l : List E) (f : Mask E) (c : Mask V) :=
  toggle l (fun e => f e && cross p c e)

def Solves (p : Instance V E) (l : List E) (f : Mask E) :=
  ∀ c, left p l f c = rhs p c

def weight (l : List E) (x w : E → Rat) := sumOn l (fun i => x i*w i)

structure Feasible (p : Instance V E) (l : List E) (x : E → Rat) : Prop where
  nn : ∀ e ∈ l, 0 ≤ x e
  odd : ∀ c, rhs p c=true → 1 ≤ bill l (cross p c) x

def Affordable (p : Instance V E) (l : List E) (w : E → Rat) (L : Rat) :=
  ∃ f, Solves p l f ∧ bill l f w ≤ L

def Contract (p : Instance V E) (a : V → V) : Instance V E :=
  ⟨fun e => (a (p.ends e).1,a (p.ends e).2),p.target.map a⟩

theorem contracted (p : Instance V E) (a : V → V) (c : Mask V) :
    rhs (Contract p a) c=rhs p (c ∘ a) := toggle_map _ _ _

theorem contracted_cut (p : Instance V E) (a : V → V) (c : Mask V) :
    cross (Contract p a) c = cross p (c ∘ a) := rfl

theorem contract_feasible {p : Instance V E} {l : List E} {x : E → Rat}
    (h : Feasible p l x) (a : V → V) : Feasible (Contract p a) l x := by
  refine ⟨h.nn,?_⟩
  intro c t;rw [contracted] at t
  rw [contracted_cut]
  exact h.odd _ t

theorem cross_plus (p : Instance V E) (c d : Mask V) (e : E) :
    cross p (fun v => c v ^^ d v) e = (cross p c e ^^ cross p d e) := by
  simp only [cross]
  generalize c (p.ends e).1=a
  generalize c (p.ends e).2=b
  generalize d (p.ends e).1=r
  generalize d (p.ends e).2=s
  cases a <;> cases b <;> cases r <;> cases s <;> rfl

theorem left_plus (p : Instance V E) (l : List E) (f : Mask E) (c d : Mask V) :
    left p l f (fun v => c v ^^ d v) = (left p l f c ^^ left p l f d) := by
  unfold left
  rw [←toggle_xor]
  apply toggle_agree
  intro e _
  rw [cross_plus]
  cases f e <;> simp

theorem rhs_plus (p : Instance V E) (c d : Mask V) :
    rhs p (fun v => c v ^^ d v) = (rhs p c ^^ rhs p d) := toggle_xor ..

theorem cross_flip (p : Instance V E) (c : Mask V) :
    cross p (fun v => !(c v))=cross p c := by
  funext e
  simp only [cross]
  cases c (p.ends e).1 <;> cases c (p.ends e).2 <;> rfl

theorem constant_even {p : Instance V E} {l : List E} {x : E → Rat}
    (h : Feasible p l x) (b : Bool) : rhs p (fun _ => b)=false := by
  have z : bill l (cross p (fun _ => b)) x = 0 := by
    have v : chooseOn (cross p (fun _ => b)) x = fun _ => 0 := by
      funext i;simp [chooseOn,cross]
    rw [bill,v,all_zero]
  cases e : rhs p (fun _ => b) with
  | false => rfl
  | true =>
    have d := h.odd _ e
    rw [z] at d;grind

theorem even_complement {p : Instance V E} {l : List E} {x : E → Rat}
    (h : Feasible p l x) (c : Mask V) :
    rhs p (fun i => !(c i)) = rhs p c := by
  have e := rhs_plus p c (fun _ => true)
  simpa [constant_even h true] using e

theorem weight_nn {l : List E} {x w : E → Rat}
    (a : ∀ i ∈ l, 0 ≤ x i) (b : ∀ i ∈ l, 0 ≤ w i) :
    0 ≤ weight l x w := nn_sum (fun i m => Rat.mul_nonneg (a i m) (b i m))

theorem congr_solution {p : Instance V E} {l : List E} {f g : Mask E}
    (h : Solves p l f) (v : ∀ i ∈ l, f i=g i) : Solves p l g := by
  intro c
  rw [←h]
  exact toggle_agree (fun i m => by rw [v i m])

theorem restrict_cost {l : List E} (m f : Mask E) (x : E → Rat) :
    bill (l.filter m) f x = bill l (fun i => m i && f i) x := by
  rw [bill,sum_mask]
  apply sumOn_congr
  intro i _
  simp only [chooseOn]
  grind

theorem restrict_parity (p : Instance V E) (l : List E) (m f : Mask E) (c : Mask V) :
    left p (l.filter m) f c=left p l (fun i => m i && f i) c := by
  unfold left
  rw [toggle_filter]
  simp only [Bool.and_assoc]

theorem solve_empty {p : Instance V E} {x : E → Rat} (h : Feasible p [] x)
    (w : E → Rat) : Affordable p [] w (weight [] x w) := by
  refine ⟨fun _ => false,?_,Rat.le_refl⟩
  intro c
  cases e : rhs p c
  · rfl
  · have b : (1:Rat) ≤ 0 := h.odd c e;grind

end OnlineRTSP.Join
