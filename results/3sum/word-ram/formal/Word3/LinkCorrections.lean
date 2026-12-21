import Word3.LinkVisitWrite

/-! One chosen level, including the empty-displacement case. The
entire charged sweep yields adjust and its all-return word budget. -/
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

theorem for_updates (r : Runway P C x B s D z) (free : Independent C)
    (program : Relative (session C P) (choice hb P)
      (fun y => S y.1) (fun y => fa y.1) (fun y => fb y.1) (fun y => δ y.1) body z)
    (hj : j ≤ (P x).len)
    (hf : C.fence x ≤ K) (h21 : m 21 = ((K+M:ℕ):ℤ))
    (area : K+M ≤ s) (cells : ∀ a, (S x).valid a → (S x).atWord a < M)
    (space : Placed (P x) hb (K+M) s) (hn : (P x).extent j ≤ D.limit)
    (v : State (P x).Cell) (saved : Saved B K M (S x) origin v m)
    (budget : v.1 + δ x * (P x).amount hj ≤ D.limit)
    (live : Live C x D B s j m) (ok : Safe D B m)
    (h16 : m 16 = (P x).extent j) (h19 : m 19=1) :
    Achieves D (descend (translate (updateBody K body))) m
      (levelTime ((P x).duration hj true) (fee (C.n x) z+17)) fun n =>
        Except16 B s m n ∧ Safe D B n ∧
        Saved B K M (S x) origin (v.1 + δ x * (P x).amount hj,
          (P x).result hj (fa x) (fb x) v.2) n ∧ n 16=0 := by
  let f := fun i => (P x).atOrdinal hb hj i
  let cost := fun i => (f i).work true
  let cnt := fun i => (f i).count
  let Q := Saved B K M (S x) origin
  let L := fun n => Live C x D B s j n ∧ n 21 = ((K+M:ℕ):ℤ)
  have l : 38 ≤ B := r.low
  have count : sumN ((P x).extent j) cnt = (P x).amount hj :=
    (P x).amount_eq hb hj
  have work : sumN ((P x).extent j) cost = (P x).duration hj true :=
    (P x).duration_eq hb hj true
  have stable (v : State (P x).Cell) (m n : Store) (q : Q v m) (e : ∀ i ≥ B, n i=m i) :
      Q v n :=
    ⟨⟨fun _ h => (e _ (Nat.le_add_right _ _)).trans (q.1.val _ h),q.1.mag⟩,
      fun _ hj he => (e _ (Nat.le_add_right _ _)).trans (q.2 _ hj he)⟩
  have move (m n : Store) (q : L m) (e : Except16 B s m n) : L n :=
    ⟨Live.preserve r q.1 e,(e.2 _ (by decide) (by decide) (.inl (by omega))).trans q.2⟩
  have h := visits (body:=translate (updateBody K body)) (N:=(P x).extent j)
    (c:=fee (C.n x) z+17) r.low r.area Q Prod.fst (δ x) cost cnt
    ((P x).delta hb hj (fa x) (fb x) (δ x)) stable (fun _ _ _ => le_rfl)
    L move (fun i hi v m state q h16 fit h => visit_write r free program
      state.1.1 state.1.2.1 fit hj hi state.1.2.2 h16 hf state.2 area cells
      (space _ hj i hi) v q h)
    v ok ⟨live,h21⟩ saved (by rw [count];exact budget) h16 h19 hn
  rw [(P x).result_eq hb hj,work] at h
  refine h.le ?_
  have h' := (P x).duration_min hj true
  unfold stepsTime levelTime
  rw [Nat.add_mul 565, Nat.mul_assoc 32,mul_comm (fee (C.n x) z + 17)]
  omega

end Host
end Word3.Probe.Link
