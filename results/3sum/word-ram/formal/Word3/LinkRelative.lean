import Word3.LinkOffset

/-! A single fixed compiler supports any larger common scratch prefix.
The accepting branch includes the extra offset addition. -/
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

def Relative (C : Context X) (s : X → Sample α b)
    (S : (x : X) → Array (Site (s x))) (fa fb : X → α → ℤ) (δ : X → ℕ)
    (body : ℕ → Ram.Code) (k₀ : ℕ) :=
  ∀ K x D m, 44 ≤ C.fence x → K ≤ D.limit → Enough C k₀ x D → C.ready x D m → Ram.Fits D.limit m →
    ∀ base : ℕ, C.fence x ≤ base → ((s x).leftTab base).stop ≤ D.words → m 24 = (base:ℤ) →
    FitsArray D ((S x).shift K) →
    disjoint (C.fence x) ((s x).rightTab base) ((s x).leftTab base) ((S x).shift K) →
    ∀ v : State (Site (s x)), Held ((S x).shift K) v m → v.1+δ x*(s x).count ≤ D.limit →
      Achieves D (body K) m ((s x).work true * fee (C.n x) k₀) fun n =>
        Held ((S x).shift K) (v.1+δ x*(s x).count,(s x).correct (fa x) (fb x) v.2) n ∧
        Ram.Fits D.limit n ∧ ∀ j ≥ C.fence x, j < base ∨ ((s x).leftTab base).stop ≤ j →
          (∀ q, ((S x).shift K).valid q → j ≠ ((S x).shift K).atWord q) → n j=m j

theorem Pay.relative (h : Feed C s) (pay : Pay C s S fa fb δ)
    (low : C.first ≤ 40) (free : Independent C) :
    ∃ body k₀, Relative C s S fa fb δ body k₀ := by
  obtain ⟨kernel,u,prog⟩ := h.compile low free
  obtain ⟨config,w,head⟩ := h.configure_run low
  obtain ⟨test,v,valid⟩ := pay.code h low
  let a := u+w+v
  obtain ⟨t,bound⟩ := (h.rates a).add (Tiny.const C.n 37)
  refine ⟨fun K => .seq config (enter (kernel.correct (offsetCheck K test))),a+t,?_⟩
  intro K x D m hf hK ok data fit base lo hi h24 cells dis initial held room
  have cap := ok.into (Nat.le_add_right a t)
  have plan := prog a (by unfold a;omega) x D cap base lo hi
  have cost := (pass_rate _ _ _ _ _ _ plan (fee (C.n x) a+37)).2
  have total := (bound x).trans (fee_mono _ (Nat.le_add_left t a))
  have estimate := account (work_pos (s x) true) cost (extra:=fee (C.n x) a)
    (t:=fee (C.n x) (a+t)) (by dsimp only [Rate,Charges.rate] at total;unfold Charges.rate;omega)
  refine Achieves.le ?_ estimate
  apply (head a (by unfold a;omega) x D m cap data fit base h24).seq
  rintro y ⟨size,_,total,fy,ey⟩
  apply enter_run plan.setup ((s x).tables base) plan.context size fy (free data)
  intro u start fu eu _ h20'
  have live : Held ((S x).shift K) initial u :=
    ⟨fun q hq => (eu _ (dis _ hq).1).trans ((ey _ (dis _ hq).1).trans
      (held.val q hq)),held.mag⟩
  have run := correct_run b (s x).ids (s x).R (s x).g (s x).t (s x).L (s x).τ
    (s x).r (s x).l (fa x) (fb x) plan cells dis (fun _ _ h _ => free h)
    (check:=offsetCheck K test) (fee:=fee (C.n x) a+37)
    (fun i hi j hj e he hp => extract_shift hf hK cells cap.short
      (valid a (by unfold a;omega) x D cap i hi j hj e he hp)) start fu (h20'.trans total)
    initial live room
  exact run.imp fun _ q => ⟨q.1,q.2.2.1,fun _ hj ht outside =>
    (q.2.2.2.2 _ hj ht outside).trans ((eu _ hj).trans (ey _ hj))⟩

end Word3.Probe.Link
