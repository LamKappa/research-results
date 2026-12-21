import Word3.LinkCompute

/-! Converting the uniform polylogarithmic local plans to charged
callbacks. All code is fixed before choosing a row or an input size. -/
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Probe.Link
open Ram
open scoped Classical

variable {X Y : Type} {C : Context X} {E : Context Y} {x : X} {y : Y}
  {D : Device} {f : X → ℤ} {v : X → ℕ} {π : Y → X}
  {r b c z : ℕ} {m n : Store} {body : Code}

structure Enough (C : Context X) (b : ℕ) (x : X) (D : Device) : Prop where
  size : b ≤ C.fence x
  room : C.fence x ≤ D.words
  short : D.words ≤ D.limit
  bound : (C.n x+2)^b ≤ D.limit

theorem Enough.into (h : Enough C b x D) (le : c ≤ b) :
    Enough C c x D :=
  ⟨le.trans h.size,h.room,h.short,(raised (size_two _) le).trans h.bound⟩

theorem Enough.pull (e : Embeds E C π) (h : Enough C b (π y) D) : Enough E b y D :=
  ⟨h.size.trans_eq (e.fence y).symm,(e.fence y).le.trans h.room,h.short,
    by rw [e.n];exact h.bound⟩

theorem Enough.init (h : Enough C b x D) (hx : C.ready x D m) (fit : Ram.Fits D.limit m)
    {t w : ℕ} (ht : t ≤ b) (hw : w ≤ b) : Init C x D m t w :=
  ⟨hx,ht.trans h.size,h.room,h.short,(h.into hw).bound,fit⟩

def fee (n b : ℕ) := (Ram.bits n)^b

theorem fee_mono (n : ℕ) (h : c ≤ b) : fee n c ≤ fee n b := raised (bits_two _) h

theorem fee_tiny (f : X → ℕ) (b : ℕ) : Tiny f (fun x => fee (f x) b) :=
  ⟨b,fun _ => le_rfl⟩

def box (C : Context X) (f : X → ℤ) (dst : ℕ) (body : Code) (b : ℕ) :=
  ∀ z ≥ b, ∀ x D m, Enough C z x D → C.ready x D m → Ram.Fits D.limit m →
    Achieves D body m (fee (C.n x) z) fun n => n dst=f x ∧ Saves (C.fence x) dst m n

theorem compile_box (low : C.first ≤ 40) (h : Fast C f) (dst : ℕ) (hd : dst ≤ 40) :
    ∃ body b, box C f dst body b := by
  obtain ⟨q⟩ := h.program 40 low
  refine ⟨.seq q.code (.atom (.copy dst 40)),q.finish+q.word+q.clock+18,?_⟩
  intro z hz x D m e live fit
  have init := e.init live fit (by omega : q.finish ≤ z) (by omega : q.word ≤ z)
  obtain ⟨n,t,run,clock,keep,read⟩ := q.run init
  have hslot := init.addr q.large
  have p : Run D.input D.length D.words D.limit (.atom (.copy dst 40))
      n (Ram.set n dst (n 40)) 16 :=
    .atom ⟨by omega,hslot⟩ (run.safe fit _)
  have bound : t+16+1 ≤ fee (C.n x) z :=
    (plus_bound (bits_two _) clock (fixed (bits_two _) 17)).trans (fee_mono _ (by omega))
  have := e.size
  have := q.large
  exact ⟨_,_,run.seq p,bound,(set_same ..).trans read,
    ⟨fun _ _ hj h' => (set_ne _ _ h').trans (keep _ (.inl hj)),
      fun _ _ => (set_ne _ _ (by omega)).trans (keep _ (.inr (by omega)))⟩⟩

structure Scope (C : Context X) (π : Y → X) where
  watch : Y → Store → Prop
  stable : ∀ {y m n}, watch y m → (∀ j < 40, n j=m j) → watch y n

namespace Scope
variable (q : Scope C π) (low : C.first ≤ 40)

def ctx (low : C.first ≤ 40) : Context Y where
  n y := C.n (π y)
  first := 40
  fence y := C.fence (π y)
  ready y D m := C.ready (π y) D m ∧ q.watch y m
  stable h e := ⟨C.stable h.1 (e.expand low le_rfl),q.stable h.2 (fun _ hi => e _ (.inl hi))⟩

theorem down (low : C.first ≤ 40) : Embeds (q.ctx low) C π :=
  ⟨fun _ => rfl,low,fun _ => rfl,fun h => h.1⟩

end Scope
end Word3.Probe.Link
