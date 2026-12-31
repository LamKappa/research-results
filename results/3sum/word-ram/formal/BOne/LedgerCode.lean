import BOne.LedgerHit

/-! The shared shift and tag permit reconstruction by a fixed
finite function. Its fallback cannot be taken by a matched pair. -/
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

def localRestore (l : LL T) (r : RR T) :=
  if h : r.1 = l.1 then
    T.L.pack l.1.1 ⟨l.1.2,l.2.1,cast (congrArg (Right T) h) r.2⟩
  else (0,fun _ => false)

theorem restore_read (a : LRead T B s d t i) (u : RRead T B s d t v) :
    Series B (N:=s) (fun x => restored T (d x) (t x) (v x) (i x)) := by
  refine ((a.pair u).map (Function.uncurry (localRestore T))).change ?_
  intro x
  funext l
  dsimp only [Function.uncurry,localRestore,lword,rword,Mixed.pair]
  rw [dite_eq_left rfl]
  rfl

theorem test_read (w : Width B s) (a : LRead T B s d t i) (u : RRead T B s d t v) :
    Tests B (fun x => selected T (d x) (restored T (d x) (t x) (v x) (i x))) := by
  have y := (a.map (fun z => z.1.1)).pair (restore_read T a u)
  exact (every y w (Function.uncurry (localTest T))).change fun _ => Iff.rfl

theorem address (w : Width B s) (a : LRead T B s d t i) (u : RRead T B s d t v) :
    NatFast B (fun x =>
      (dest (Screen.decode T.book (restored T (d x) (t x) (v x) (i x)))).val) := by
  have r := decode_word T (restore_read T a u)
  exact (r.map fun z => (z.1.1,z.2)).pack w Fintype.card_pos (Fintype.equivFin _)

theorem weight (h : Readable B p m s D) (gain : Access B s (fun x => Names.gain T.g (b*s x)))
    (a : LRead T B s d t i) (u : RRead T B s d t v) (z : Series B (N:=s) j) :
    Ram.Fast B (fun x => payload T (D x) (d x) (t x) (v x) (j x) (i x)) := by
  have l := (h.fields B.self (fun x => (listing T (d x) (t x) (i x)).2)
    (a.map fun z => z.2.2.1) (a.map fun z => z.2.2.2)).2.2.2.2.2.2.1
  have r := (h.fields B.self (fun x => (parts T (d x) (t x)).y (v x) (j x))
    (u.map (src T)) z).2.2.2.2.2.2.2
  have g := gain B.self d (a.map fun z => z.1.1)
  exact Ram.Fast.ite (test_read T h.length a u) (g.mul (l.mul r)) (.const B 0)

theorem post (h : Readable B p m s D) (gain : Access B s (fun x => Names.gain T.g (b*s x)))
    (a : LRead T B s d t i) (u : RRead T B s d t v) (z : Series B (N:=s) j) :
    Adds B (fun _ => 0) (fun _ => 1) (M:=fun x => Emitter.card p m (s x))
      (fun x => give T (D x) (d x) (t x) (v x) (j x) (i x)) :=
  single_update (j:=fun x => dest (Screen.decode T.book (restored T (d x) (t x) (v x) (i x))))
    (address T h.length a u) (weight T (j:=j) h gain a u z)

end BOne.Join
