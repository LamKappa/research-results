import Word3.LinkPay

/-! One uniform correction program. It returns the complete array
specified by onePass, on the run whose headers, directories, matches,
verification, signed writes and memory frames are charged here. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram
open scoped Classical

variable {X : Type} {C : Context X} {p k : ℕ} {n d a : X → ℕ}
open Phys Axes

variable {α : Type} [Fact p.Prime] {b : Fixed p k}

variable {s : X → Sample α b} {fa fb : X → α → ℤ} {δ : X → ℕ}

variable {S : (x : X) → Array (Site (s x))}

def Sample.correct (s : Sample α b) (fa fb : α → ℤ) (B : Site s → ℤ) :=
  onePass b s.R s.g s.L s.r s.l fa fb (s.τ,s.ids,s.t) B

def Corrects (C : Context X) (s : X → Sample α b)
    (S : (x : X) → Array (Site (s x))) (fa fb : X → α → ℤ) (δ : X → ℕ)
    (body : Ram.Code) (k₀ : ℕ) :=
  ∀ x D m, Enough C k₀ x D → C.ready x D m → Ram.Fits D.limit m →
    ∀ base : ℕ, C.fence x ≤ base → ((s x).leftTab base).stop ≤ D.words → m 24 = (base:ℤ) →
    FitsArray D (S x) →
    disjoint (C.fence x) ((s x).rightTab base) ((s x).leftTab base) (S x) →
    ∀ v : State (Site (s x)), Held (S x) v m → v.1+δ x*(s x).count ≤ D.limit →
      Achieves D body m ((s x).work true * fee (C.n x) k₀) fun n =>
        Held (S x) (v.1+δ x*(s x).count,(s x).correct (fa x) (fb x) v.2) n ∧
        Ram.Fits D.limit n ∧ ∀ j ≥ C.fence x, j < base ∨ ((s x).leftTab base).stop ≤ j →
          (∀ q, (S x).valid q → j ≠ (S x).atWord q) → n j=m j

theorem Pay.correct (h : Feed C s) (pay : Pay C s S fa fb δ)
    (low : C.first ≤ 40) (free : Independent C) :
    ∃ body k₀, Corrects C s S fa fb δ body k₀ := by
  obtain ⟨kernel,u,prog⟩ := h.compile low free
  obtain ⟨config,w,head⟩ := h.configure_run low
  obtain ⟨test,v,valid⟩ := pay.code h low
  let a := u+w+v
  obtain ⟨t,bound⟩ := h.rates a
  refine ⟨.seq config (enter (kernel.correct test)),a+t,?_⟩
  intro x D m ok data fit base lo hi h24 cells dis initial held room
  have cap := ok.into (Nat.le_add_right a t)
  have plan := prog a (by unfold a;omega) x D cap base lo hi
  have cost := (pass_rate _ _ _ _ _ _ plan (fee (C.n x) a)).2
  have estimate := account (work_pos (s x) true) cost
    ((bound x).trans (fee_mono _ (Nat.le_add_left t a)))
  refine Achieves.le ?_ estimate
  apply (head a (by unfold a;omega) x D m cap data fit base h24).seq
  rintro y ⟨size,_,total,fy,ey⟩
  apply enter_run plan.setup ((s x).tables base) plan.context size fy (free data)
  intro u start fu eu _ h20'
  have live : Held (S x) initial u :=
    ⟨fun q hq => (eu _ (dis _ hq).1).trans ((ey _ (dis _ hq).1).trans
      (held.val q hq)),held.mag⟩
  have run := correct_run b (s x).ids (s x).R (s x).g (s x).t (s x).L (s x).τ
    (s x).r (s x).l (fa x) (fb x) plan cells dis (fun _ _ h _ => free h)
    (valid a (by unfold a;omega) x D cap) start fu (h20'.trans total)
    initial live room
  exact run.imp fun _ q => ⟨q.1,q.2.2.1,fun _ hj ht outside =>
    (q.2.2.2.2 _ hj ht outside).trans ((eu _ hj).trans (ey _ hj))⟩

end Word3.Probe.Link
