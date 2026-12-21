import Word3.LinkPayments

/-! A physical update uses the exact same directory builders as the
trial. Its private workspace begins beyond the live result matrix.
Invalid rows in that matrix are preserved throughout. -/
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

def Saved {A : Type} (B K M : ℕ) (S : Array A) (m : Store) (v : State A) (n : Store) :=
  Held (S.shift K) v (view B n) ∧
    ∀ j < M, (∀ a, S.valid a → j ≠ S.atWord a) → n (B+(K+j))=m (B+(K+j))

def updateBody (K : ℕ) (body : ℕ → Ram.Code) :=
  Ram.Code.seq (.atom (.const 1 12)) (.seq (.atom (.input 24 1)) (body K))

theorem visit_write (r : Runway P C x B s D z)
    (free : Independent C)
    (program : Relative (session C P) (choice hb P)
      (fun y => S y.1) (fun y => fa y.1) (fun y => fb y.1) (fun y => δ y.1) body z)
    (pos : point B s D C x m) (base : m 0=B) (ok : Safe D B m)
    (hj : j ≤ (P x).len) (hi : i < (P x).extent j) (h15 : m 15=j) (h16 : m 16=i)
    (hf : C.fence x ≤ K) (h21 : m 21 = ((K+M:ℕ):ℤ))
    (area : K+M ≤ s) (cells : ∀ a, (S x).valid a → (S x).atWord a < M)
    (space : (((P x).atOrdinal hb hj i).leftTab (K+M)).stop ≤ s)
    (v : State (P x).Cell) (saved : Saved B K M (S x) origin v m)
    (budget : v.1 + δ x * ((P x).atOrdinal hb hj i).count ≤ D.limit) :
    Achieves D (translate (updateBody K body)) m
      (visitorCost (((P x).atOrdinal hb hj i).work true * (fee (C.n x) z+17))) fun n =>
        outer B s m n ∧ Safe D B n ∧ Saved B K M (S x) origin
          (v+(P x).delta hb hj (fa x) (fb x) (δ x) i) n := by
  let y : Visit P := ⟨x,⟨j,Nat.lt_succ_of_le hj⟩,⟨i,hi⟩⟩
  let d := localDev D B s m
  have cap : Enough (session C P) z y d := (r.enough m).pull (session_down C P)
  have := r.low
  have := r.fence
  have := r.top
  have := r.area.space
  have := r.area.short
  have w : d.words=s := rfl
  have ww : d.limit=D.limit := rfl
  let u := Ram.set (view B m) 1 12
  let q := Ram.set u 24 ((K+M:ℕ):ℤ)
  have a₁ : Run d.input d.length d.words d.limit (.atom (.const 1 12)) (view B m) u 16 :=
    .atom (by change 1 < d.words;omega)
      (by change Int.natAbs 12 ≤ d.limit;omega)
  have read : d.input 12 = ((K+M:ℕ):ℤ) := h21
  have a₂ : Run d.input d.length d.words d.limit (.atom (.input 24 1)) u q 16 := by
    have hd : d.length=B-9 := rfl
    have hu : u 1=12 := set_same ..
    have he : Instr.value d.input u (.input 24 1) = ((K+M:ℕ):ℤ) := by
      rw [Instr.value,hu];exact read
    have t := Run.atom (input:=d.input) (r:=d.length) (s:=d.words) (w:=d.limit)
      (m:=u) (a:=.input 24 1) (by simp only [Instr.access,hu];omega)
      (by rw [he,Int.natAbs_natCast];omega)
    simpa only [Instr.step,Instr.dest,he] using t
  have live : (session C P).ready y d q :=
    ⟨free pos,by change 8 ≤ B-9;omega,h15,h16⟩
  have high (j : ℕ) (hj : K ≤ j) : q j = view B m j :=
    (set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))
  have ht : Held ((S x).shift K) v q :=
    ⟨fun _ ha => (high _ (Nat.le_add_right _ _)).trans (saved.1.val _ ha),saved.1.mag⟩
  have arr : FitsArray d ((S x).shift K) :=
    ⟨by omega,fun a ha => by have := cells a ha;dsimp only [Array.shift];omega⟩
  have apart : disjoint (C.fence x) (((P x).atOrdinal hb hj i).rightTab (K+M))
      (((P x).atOrdinal hb hj i).leftTab (K+M)) ((S x).shift K) :=
    fun a ha => ⟨hf.trans (Nat.le_add_right ..),.inl (Nat.add_lt_add_left (cells a ha) _)⟩
  obtain ⟨n,t,run,c,ans,_,keep⟩ :=
    program K y d q (by change 44 ≤ C.fence x;omega) (by omega) cap live
      (a₂.safe (a₁.safe ok)) (K+M) (hf.trans (Nat.le_add_right _ _))
      space (set_same ..) arr apart v ht budget
  let update := v+(P x).delta hb hj (fa x) (fb x) (δ x) i
  have final : Held ((S x).shift K) update n := by
    unfold update
    rw [(P x).delta_eq hb hj]
    exact ans
  have holes (j : ℕ) (hj : j < M) (he : ∀ a, (S x).valid a → j ≠ (S x).atWord a) :
      n (K+j) = origin (B+(K+j)) := by
    have hv := keep (K+j) (hf.trans (Nat.le_add_right _ _)) (.inl (by omega))
      (fun a ha e => he _ ha (Nat.add_left_cancel e))
    exact hv.trans ((high _ (Nat.le_add_right _ _)).trans (saved.2 _ hj he))
  let H := fun n => Held ((S x).shift K) update n ∧
    ∀ j < M, (∀ a, (S x).valid a → j ≠ (S x).atWord a) → n (K+j) = origin (B+(K+j))
  have h : Achieves d (updateBody K body) (view B m)
      (16+(((P x).atOrdinal hb hj i).work true * (fee (C.n x) z+17))+1) H := by
    refine ⟨_,_,a₁.seq (a₂.seq run),?_,final,holes⟩
    change t ≤ ((P x).atOrdinal hb hj i).work true * fee (C.n x) z at c
    have h' := work_pos ((P x).atOrdinal hb hj i) true
    rw [Nat.mul_add]
    omega
  exact simulate r.area base ok h

end Host
end Word3.Probe.Link
