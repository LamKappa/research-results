import Word3.LinkHeader

/-! Uniform trial code. Directory allocation, generation, construction,
queries and all integer length additions occur on the same run. The
event count is used only on the right-hand side of the clock bound. -/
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

variable {s : X → Sample α b}

def Rate (s : Sample α b) (n z : ℕ) :=
  (metric n z).rate s.r.width s.l.width (fee n z)

theorem Feed.rates (h : Feed C s) (z : ℕ) :
    Tiny C.n (fun x => Rate (s x) (C.n x) z + fee (C.n x) z + 971) :=
  ((h.rate z).add (fee_tiny _ _)).add (Tiny.const _ _)

theorem work_pos (s : Sample α b) (full : Bool) : 1 ≤ s.work full := by
  apply le_trans _ (event_min s.L s.adapt s.τ s.g s.r s.l full)
  omega

theorem account {work extra price rate t : ℕ} (pos : 1 ≤ work)
    (hp : price ≤ work * rate)
    (he : rate + extra + 971 ≤ t) :
    extra + 87 + (price+883) + 1 ≤ work * t := by
  have h1 := Nat.mul_le_mul_left work he
  rw [Nat.mul_add,Nat.mul_add] at h1
  have h2 := Nat.mul_le_mul_right extra pos
  have h3 := Nat.mul_le_mul_right 971 pos
  omega

def Counts (C : Context X) (s : X → Sample α b) (body : Ram.Code) (k₀ : ℕ) :=
  ∀ x D m, Enough C k₀ x D → C.ready x D m → Ram.Fits D.limit m →
    ∀ base : ℕ, C.fence x ≤ base → ((s x).leftTab base).stop ≤ D.words → m 24 = (base:ℤ) →
    ∀ z : ℕ, m 19 = (z:ℤ) → z+(s x).count ≤ D.limit →
      Achieves D body m ((s x).work false * fee (C.n x) k₀) fun n =>
        n 19 = ((z+(s x).count:ℕ):ℤ) ∧ Ram.Fits D.limit n ∧
        ∀ j ≥ C.fence x, j < base ∨ ((s x).leftTab base).stop ≤ j → n j=m j

theorem Feed.trial (h : Feed C s) (low : C.first ≤ 40) (free : Independent C) :
    ∃ body k₀, Counts C s body k₀ := by
  obtain ⟨kernel,u,prog⟩ := h.compile low free
  obtain ⟨config,v,head⟩ := h.configure_run low
  let a := u+v
  obtain ⟨t,bound⟩ := h.rates a
  refine ⟨.seq config (enter kernel.trial),a+t,?_⟩
  intro x D m ok data fit base lo hi h24 z h19 room
  have cap := ok.into (Nat.le_add_right a t)
  have plan := prog a (Nat.le_add_right ..) x D cap base lo hi
  have p := (pass_rate _ _ _ _ _ _ plan 0).1
  have he : (metric (C.n x) a).rate (s x).r.width (s x).l.width 0 ≤
      Rate (s x) (C.n x) a := by unfold Rate Charges.rate;omega
  have cost := p.trans (Nat.mul_le_mul_left _ he)
  have estimate := account (work_pos (s x) false) cost
    ((bound x).trans (fee_mono _ (Nat.le_add_left t a)))
  refine (Achieves.le ?_ estimate)
  apply (head a (Nat.le_add_left ..) x D m cap data fit base h24).seq
  rintro y ⟨size,cur,total,fy,ey⟩
  apply enter_run plan.setup ((s x).tables base) plan.context size fy (free data)
  intro u start fu eu h19' h20'
  have run := trial_run _ _ _ _ _ _ plan start fu (h20'.trans total)
    (h19'.trans (cur.trans h19)) room
  exact run.imp fun _ q => ⟨q.1,q.2.2.2.1,
    fun _ hj ht => (q.2.2.2.2 _ hj ht).trans ((eu _ hj).trans (ey _ hj))⟩

end Word3.Probe.Link
