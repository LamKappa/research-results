import BOne.JoinDigits

/-! Word programs for each of the exact key fields and the test
for visiting all positions of a given observation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 9000
set_option synthInstance.maxSize 16384
open scoped Classical
namespace BOne.Join
open Word3 Word3.Ram BOne.Seven BOne.Size BOne.Arrays BOne.Emitter BOne.Screen Finset
variable {p m J b n : ℕ} [hp : Fact p.Prime] (T : Certificate p m J b)
variable {X Y : Type} {B : Context X} {G : Context Y} {π : Y → X} {s : X → ℕ}
    {D : (x : X) → Seven.Data p m (s x)} {P : (x : X) → Certificate.Dye p m (s x)}
    {d : (x : X) → ShiftWord p m J (s x)} {t : (x : X) → Tag p m (s x)}
variable {i : (x : X) → Fin (length T (d x) (t x))}
    {v : (x : X) → Seen T (d x) (t x)}
    {j : (x : X) → GridSite p m (s x)}

theorem left_read (h : Readable B p m s D) (k : Marked B p m s P)
    (a : LRead T B s d t i) :
    NatFast B (fun x => left T (D x) (P x) (d x) (t x) (i x)) := by
  let site := fun x => (listing T (d x) (t x) (i x)).2
  have f := a.map (fun z => z.2.2.1)
  have g := a.map (fun z => z.2.2.2)
  have u := (color_at (z:=site) h k.toFrontMap f g).1
  have first := ((f.pair g).pair u).zip (a.map (lp T)) (·-·)
  have tail := (h.fields B.self site f g).2.1
  have val := k.last B.self (fun x => (parts T (d x) (t x)).leftDelta
    (listing T (d x) (t x) (i x)).1) (a.map (ld T))
  exact (first.pair (tail.zip val (·+·))).pack h.length Fintype.card_pos (Fintype.equivFin _)

theorem right_read (h : Readable B p m s D) (k : Marked B p m s P)
    (a : RRead T B s d t v) (b : Series B (N:=s) j) :
    NatFast B (fun x => right T (D x) (P x) (d x) (t x) (v x) (j x)) := by
  let site := fun x => (parts T (d x) (t x)).y (v x) (j x)
  let dest := fun x => ((parts T (d x) (t x)).row (v x)).1
  have z := a.map (src T)
  have u := (color_at (z:=site) h k.toFrontMap z b).2.1
  have first := (a.map (rp T)).zip ((z.pair b).pair u) (·-·)
  have tail := (h.fields B.self site z b).2.2.2.1
  have tar := (h.fields B.self dest (a.map (fun y => (recv T y).1.1))
    (a.map (fun y => (recv T y).1.2))).2.2.2.2.2.1
  have val := k.last B.self (fun x => (parts T (d x) (t x)).rightDelta (v x)) (a.map (rd T))
  exact (first.pair ((tar.zip tail (·-·)).zip val (·-·))).pack
    h.length Fintype.card_pos (Fintype.equivFin _)

def visible (a : RR T) := T.L.blank (d:=a.1.1) ⟨a.1.2,a.2⟩

theorem keep_read (h : Readable B p m s D) (k : FrontMap B p m s P)
    (a : RRead T B s d t v) :
    Tests B (fun x => keep T (D x) (P x) (d x) (t x) (v x)) := by
  have w := a.map (visible T)
  let words := fun x => representative (looks T (d x) (t x) (v x))
  have y := decode_word T (w:=words) w
  have p₁ := y.map fun q => q.1.2
  have p₂ := (color_at (z:=fun x => (Screen.decode T.book (words x)).1.1) h k
    (y.map fun q => q.1.1.1) (y.map fun q => q.1.1.2)).2.2
  exact ((canonical T h.length w).and (Series.equal h.length p₁ p₂)).change fun _ => Iff.rfl

end BOne.Join
