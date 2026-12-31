import BOne.ClipRead
import BOne.KernelScan

/-! Canonical word and visible row predicates on the short-word
machine. Each lookup is into a fixed alphabet or a charged series. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 8800
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Emitter
open Word3 Word3.Ram Seven BOne.Size BOne.Arrays
variable {p m : ℕ} [hp : Fact p.Prime] {X Y : Type} {B : Context X} {G : Context Y}
    {π : Y → X} {s : X → ℕ} {D : (x : X) → Seven.Data p m (s x)}
    {P : (x : X) → Certificate.Dye p m (s x)}
open BOne.Screen BOne.Flag
variable {J b : ℕ} (T : Certificate p m J b)
    {t : X → ℕ}

abbrev Atom (p m : ℕ) := Layout.Word (Tags p m) (Bits (Seven.length p m))

omit hp in
theorem every {A : Type} {v : (x : X) → Fin (s x) → A}
    (h : Series B v) (w : Width B s) (P : A → Prop)
    [DecidablePred fun x => ∀ i, P (v x i)] :
    Tests B (fun x => ∀ i, P (v x i)) := by
  have all : Series B (N:=s) (fun _ _ => true) := ⟨fun _ _ _ => Static.const _ _⟩
  exact (Series.equal w (h.map (fun a => decide (P a))) all).change
    fun x => by simp [funext_iff]

variable {w : (x : X) → Fin (s x) → Atom p m}
    {d : (x : X) → Fin (s x) → Space J (Seven.length p m)}

theorem decode_word (a : Series B w) :
    Series B (N:=s) (fun x => points _ (Screen.decode T.book (w x))) :=
  a.map T.book.encoding.get

theorem canonical (h : Width B s) (a : Series B w) :
    Tests B (fun x => good T.book (w x)) :=
  (every a h T.book.canonical).change fun _ => Iff.rfl

theorem in_support {K V : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype V]
    (g : Change K V J) (a n : ℕ) (d : Fin n → Grid V J) :
    (d ≠ 0 ∧ Names.gain g (a*n) d ≠ 0) ↔ d ∈ Certificate.support g a n := by
  unfold Certificate.support Shell.Depth.live
  exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ d,h⟩,fun h => (Finset.mem_filter.mp h).2⟩

theorem active (h : Width B s)
    (k : Access B s (fun x => Names.gain T.g (b*s x))) (a : Series B d) :
    Tests B (fun x => d x ∈ T.Active (s x)) := by
  have z := (Series.equal h a (zeros B s)).not
  have y : Tests B (fun x => Names.gain T.g (b*s x) (d x) = 0) :=
    (k B.self d a).eq (.const B 0)
  refine (z.and y.not).change ?_
  intro x
  exact in_support T.g b (s x) (d x)

theorem left_read (h : Readable B p m s D) (k : FrontMap B p m s P)
    (n : NatFast B t) (a : Series B w) :
    Tests B (fun x => leftTest T.book (D x) (P x) (frontClip p m (s x) (t x)) (w x)) := by
  let z := fun x => (Screen.decode T.book (w x)).1.1
  have v := decode_word T a
  have p₀ := v.map fun y => y.1.2
  have p₁ := (color_at (z:=z) h k (v.map fun y => y.1.1.1) (v.map fun y => y.1.1.2)).2.2
  have test := Series.equal h.length (initials h.length.read n p₀) (initials h.length.read n p₁)
  exact ((canonical T h.length a).and test).change fun _ => Iff.rfl

theorem feed_read (h : Readable B p m s D) (k : FrontMap B p m s P)
    (n : NatFast B t) (gain : Access B s (fun x => Names.gain T.g (b*s x))) :
    Access B s (fun x => Score.intFeed T.book (D x) (P x)
      (frontClip p m (s x) (t x)) (T.Active (s x))) := by
  intro Y G π e i hi
  have d := active T (h.length.pull e) (gain.pull e) (hi.map Prod.fst)
  have r := left_read T (h.pull e) (k.pull e) (e.nat n)
    (hi.map fun v => T.L.word v.2 (fun _ => false))
  apply (int_branch (d.and r)).change
  intro y
  unfold Score.intFeed
  exact congrArg (fun q : Decidable _ => @ite ℤ _ q 1 0) (Subsingleton.elim _ _)

end BOne.Emitter
