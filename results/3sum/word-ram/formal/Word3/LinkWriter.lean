import Word3.LinkWriteStart

/-! Uniform weighted correction on a chosen level. The caller picks
any common prefix at least as large as the compiled requirements.
Every preserved input, hole and output is tied to this execution. -/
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
variable {P : X → Panel α b} {Y : Type} {E : Context Y} {π : Y → X}
variable {S : (x : X) → Array (P x).Cell}
  {fa fb : X → α → ℤ} {δ : X → ℕ} {hb : 0 < b.batches}
namespace Host
open Ram.Relocate
variable {x : X} {B s z i j K M : ℕ} {D : Device} {m n origin : Store}
    {body : ℕ → Ram.Code}

def writeTime (work c : ℕ) := 32*c+412+(565+32*(c+17))*work

def programWrite (K : ℕ) (head : Ram.Code) (body : ℕ → Ram.Code) :=
  Ram.Code.seq (writeStart K head) (descend (translate (updateBody K body)))

structure Writer (C : Context X) (P : X → Panel α b) (hb : 0 < b.batches)
    (S : (x : X) → Array (P x).Cell) (fa fb : X → α → ℤ) (δ level size : X → ℕ)
    (sel : ∀ x, level x ≤ (P x).len) where
  code : ℕ → Ram.Code
  need : ℕ
  min : 45 ≤ need
  run : ∀ {x B s D m K}, Runway P C x B s D need → C.fence x ≤ K →
    point B s D C x m → m 0=(B:ℤ) → Safe D B m →
    K+size x ≤ s → Placed (P x) hb (K+size x) s →
    ∀ v, Held ((S x).shift K) v (view B m) → v.1 + δ x * (P x).amount (sel x) ≤ D.limit →
    Achieves D (code K) m
      (writeTime ((P x).duration (sel x) true) (fee (C.n x) need)) fun n =>
        Saved B K (size x) (S x) m
          (v.1+δ x*(P x).amount (sel x),(P x).result (sel x) (fa x) (fb x) v.2) n ∧
        Safe D B n ∧ quiet B s m n

theorem writer (h : Payments C P S fa fb δ) (hb : 0 < b.batches)
    (src : Source C P) (low : C.first ≤ 40) (free : Independent C)
    {level size : X → ℕ} (read : NatFast C level)
    (sel : ∀ x, level x ≤ (P x).len) (mem : NatFast C size)
    (cells : ∀ x i, (S x).valid i → (S x).atWord i < size x) :
    Nonempty (Writer C P hb S fa fb δ level size sel) := by
  obtain ⟨body,v,prog⟩ := h.compile hb src low free
  obtain ⟨head,u,prep⟩ := plan_header src low read sel mem
  obtain ⟨w,cost⟩ := src.cap
  let z := v+u+w+45
  refine ⟨fun K => programWrite K head body,z,by unfold z;omega,?_⟩
  intro x B s D m K r hf data base ok hi space init hv budget
  have hcap := cost x D.limit ((raised (size_two (C.n x)) (by unfold z;omega : w ≤ z)).trans r.word)
  obtain ⟨y,t₁,r₁,c₁,live,h16,h19,h21,fy,ky,ek⟩ := write_start r
    (grow_batch prep (by unfold z;omega)) hi hf base ok data
  have sv : Saved B K (size x) (S x) m init y :=
    ⟨⟨fun a ha => (ek _ (Nat.le_add_right ..)).trans (hv.val a ha),hv.mag⟩,
      fun _ _ _ => ek _ (Nat.le_add_right ..)⟩
  obtain ⟨n,t₂,r₂,c₂,frame,fn',sn,_⟩ := for_updates r free
    (grow_relative prog (by unfold z;omega)) (sel x) hf h21 hi (cells x) space
    (hcap.rows _ (sel x)) init sv budget live fy h16 h19
  exact ⟨_,_,r₁.seq r₂,by unfold levelTime at c₂;unfold writeTime;omega,
    sn,fn',ky.trans frame.quiet⟩

end Host
end Word3.Probe.Link
