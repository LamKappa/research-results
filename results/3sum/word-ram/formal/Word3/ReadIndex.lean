import Word3.FastPath
set_option autoImplicit false
namespace Word3.Ram

/-! A representation witness is allowed in an invariant. Elimination
uniformly selects one code tree for every store and every witness. -/
theorem Fast.eliminate {X Y : Type} {C : Context X} {E : Context Y} {f : X → ℤ} {π : Y → X}
    (em : Embeds E C π) (he : E.first = C.first)
    (choose : ∀ {x D m}, C.ready x D m → ∃ y, π y=x ∧ E.ready y D m)
    (hw : Bound C.n (fun x => (f x).natAbs)) (h : Fast E (fun y => f (π y))) :
    Fast C f := by
  refine ⟨hw,fun a ha => ?_⟩
  obtain ⟨p⟩ := h.program a (by omega)
  refine ⟨p.code,p.finish,p.large,p.clock,p.word,?_⟩
  intro x D m r
  obtain ⟨y,rfl,hy⟩ := choose r.data
  have init : Init E y D m p.finish p.word :=
    ⟨hy,by rw [em.fence];exact r.room,by rw [em.fence];exact r.cells,r.short,
      by rw [em.n];exact r.bound,r.valid⟩
  obtain ⟨z,t,run,ht,k,v⟩ := p.run init
  rw [em.n] at ht
  exact ⟨z,t,run,ht,k,v⟩
end Word3.Ram

namespace Word3.Trie
open Ram
variable {X : Type} {C : Context X} {B d f cap : X → ℕ} {t : X → Directory} {g : X → ℤ}

theorem Access.read (h : Access C B cap t) (hd : Width C d) (hf : NatFast C f)
    (e : ∀ {x D m}, C.ready x D m → value (B x) (d x) (t x) m (f x) = g x)
    (bound : Bound C.n fun x => (g x).natAbs) : Fast C g := by
  have index := h.path hd hf
  have loc := (h.base.add ((NatFast.const C 3).mul index)).add (NatFast.const C 2)
  apply Fast.load loc _ bound
  intro x D m hm
  have q := h.room hm
  have b := ((t x).bound (key (d x) (f x))).trans (h.top x)
  unfold past edge at q
  exact ⟨by omega,e hm⟩

def Maps (B d : ℕ) (F : ℕ → ℤ) (t : Directory) (m : Store) :=
  Holds B t m ∧ ∀ i < 2^d, value B d t m i = F i

theorem Maps.move {b d : ℕ} {F : ℕ → ℤ} {t : Directory} {m n : Store}
    (h : Maps b d F t m) (r : region b t m n) : Maps b d F t n :=
  ⟨h.1.of_region r,fun i hi => (r.data _).trans (h.2 i hi)⟩

def Present (B d high : ℕ) (F : ℕ → ℤ) (m : Store) :=
  ∃ t, t.top ≤ high ∧ Maps B d F t m

theorem Present.move {b d high : ℕ} {F : ℕ → ℤ} {m n : Store}
    (h : Present b d high F m) (f : ∀ i, b ≤ i → i < past b high → n i = m i) :
    Present b d high F n := by
  obtain ⟨t,ht,ht'⟩ := h
  exact ⟨t,ht,ht'.move (fun i hi he => f i hi (by unfold past edge at *;omega))⟩

abbrev Shapes (cap : X → ℕ) := (x : X) × {t : Directory // t.top ≤ cap x}

def extended (C : Context X) (B d cap : X → ℕ) (F : X → ℕ → ℤ) : Context (Shapes cap) where
  n y := C.n y.1
  first := C.first
  fence y := C.fence y.1
  ready y D m := C.ready y.1 D m ∧ C.fence y.1 ≤ B y.1 ∧
    Maps (B y.1) (d y.1) (F y.1) y.2.val m
  stable := by
    rintro y D m n ⟨h,l,p⟩ g
    exact ⟨C.stable h g,l,p.move (fun i hi _ => g i (.inr (l.trans hi)))⟩

theorem query_fast {F : X → ℕ → ℤ} (hb : NatFast C B) (hd : Width C d)
    (size : Bound C.n cap)
    (present : ∀ {x D m}, C.ready x D m →
      C.fence x ≤ B x ∧ past (B x) (cap x) ≤ D.words ∧ Present (B x) (d x) (cap x) (F x) m)
    (hf : NatFast C f) (hi : ∀ x, f x < 2^d x)
    (eq : ∀ x, F x (f x) = g x)
    (hw : Bound C.n (fun x => (g x).natAbs)) : Fast C g := by
  let E := extended C B d cap F
  have em : Embeds E C Sigma.fst := ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => h.1⟩
  have a : Access E (B ∘ Sigma.fst) (cap ∘ Sigma.fst) (fun x => x.2.val) :=
    ⟨em.nat hb,em.bound size,fun y => y.2.property,
      fun h => (present h.1).2.1,fun h => h.2.2.1⟩
  apply Fast.eliminate em rfl _ hw
  · exact a.read (hd.pull em) (em.nat hf)
      (fun {y _ _} h => (h.2.2.2 _ (hi y.1)).trans (eq _)) (em.bound hw)
  · intro x D m h
    obtain ⟨l,_,t,ht,g⟩ := present h
    exact ⟨⟨x,⟨t,ht⟩⟩,rfl,h,l,g⟩

end Word3.Trie
