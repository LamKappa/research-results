import RP.SF167.PortMasks
namespace R67.Cycles
open Finset
open scoped Classical
noncomputable section
variable {V E D : Type} [Fintype D] [DecidableEq D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P Q : Finset E} {x y z u : V} {i j k : Mask D}


abbrev Link (V D : Type) := V × V × Mask D
abbrev Chart (V D : Type) := V → V × Mask D
def links (g : Net V E D) (P Q : Finset E) : Finset (Link V D) :=
  ((P ∪ Q).image fun e => ((g.ends e).1,(g.ends e).2,(0 : Mask D))) ∪
  (univ.image fun d => ((g.ask d).1,(g.ask d).2,Port.unitName d))

def mark (s : Chart V D) (a : Link V D) :=
  (s a.1).2 + a.2.2 - (s a.2.1).2
def combine (a : Link V D) (s : Chart V D) : Chart V D := fun v =>
  if (s v).1=(s a.2.1).1 then ((s a.1).1,mark s a+(s v).2) else s v
def blank (V D : Type) : Chart V D := fun v => (v,0)
def scan (l : List (Link V D)) := l.foldr combine (blank V D)
def masks [QCode V] [QCode D] (g : Net V E D) (P Q : Finset E) :=
  (links g P Q).image (mark (scan (links g P Q).serial))

def Path (g : Net V E D) (P Q : Finset E) (x y : V) (i : Mask D) :=
  ∃ f : E → Bit, ∀ l,g.closed P l →
    l x-l y=pair (g.sig l) i + ∑ e∈Q,g.jump l e*f e

omit [DecidableEq D] in
theorem plus (i j k : Mask D) : pair i (j+k)=pair i j+pair i k := by
  simp only [pair,Pi.add_apply,mul_add,sum_add_distrib]
omit [DecidableEq D] in
theorem minus (i j k : Mask D) : pair i (j-k)=pair i j-pair i k := by
  simp only [pair,Pi.sub_apply,mul_sub,sum_sub_distrib]

omit [DecidableEq E] [DecidableEq V] in
omit [DecidableEq D] in
theorem Path.join (h : Path g P Q x y i) (h' : Path g P Q y z j) :
    Path g P Q x z (i+j) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  refine ⟨p+q,fun l hl => ?_⟩
  simp only [Pi.add_apply,mul_add,sum_add_distrib,plus]
  rw [show l x-l z = (l x-l y)+(l y-l z) by ring,hp l hl,hq l hl]
  ring

omit [DecidableEq E] [DecidableEq V] in
omit [DecidableEq D] in
theorem Path.close (h : Path g P Q x z i) (h' : Path g P Q y z j) :
    Path g P Q x y (i-j) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := h'
  refine ⟨p-q,fun l hl => ?_⟩
  simp only [Pi.sub_apply,mul_sub,sum_sub_distrib,minus]
  rw [show l x-l y = (l x-l z)-(l y-l z) by ring,hp l hl,hq l hl]
  ring

omit [DecidableEq D] [DecidableEq E] [DecidableEq V] in
theorem Path.real (h : Path g P Q x x i) : g.realizes P Q i := by
  obtain ⟨p,hp⟩ := h
  refine ⟨-p,fun l hl => ?_⟩
  simp only [Pi.neg_apply,mul_neg,sum_neg_distrib]
  have he := hp l hl
  rw [sub_self,eq_comm] at he
  exact eq_neg_of_add_eq_zero_left he

omit [DecidableEq D] [DecidableEq E] [DecidableEq V] in
theorem unmarked (g : Net V E D) (P Q : Finset E) (x : V) : Path g P Q x x 0 :=
  ⟨0,by intros;simp [pair]⟩
theorem certified {a : Link V D} (ha : a∈links g P Q) :
    Path g P Q a.1 a.2.1 a.2.2 := by
  rcases mem_union.mp ha with hr|hv
  · obtain ⟨e,he,rfl⟩ := mem_image.mp hr
    obtain ⟨f,hf⟩ := g.walk_routes (g.walk_edge he)
    refine ⟨f,fun l hl => ?_⟩
    simpa [pair] using hf l hl
  obtain ⟨d,_,rfl⟩ := mem_image.mp hv
  refine ⟨0,fun l _ => ?_⟩
  simp [Port.at_name,Net.sig]

end
end R67.Cycles
