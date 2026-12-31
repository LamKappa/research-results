import BOne.StoredMenus
import BOne.SecondTest

/-! Produce the affine front map and linear tail map from arrays
of menu indices. The concatenation and transposition are the same
ones used in the functional score definitions. -/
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
open BOne.MenuCode
variable {r : (x : X) → Scheme p m (s x)}

abbrev frontDim (m s : ℕ) := positionLength m s + 1
abbrev frontRows (m s : ℕ) := colorBits*m*s
abbrev tailRows (m s : ℕ) := tailBits*m*s
abbrev CodesF (B : Context X) (p m : ℕ) [Fact p.Prime] (s : X → ℕ) :=
  Codes B p 2 (fun x => frontDim m (s x)) (fun x => frontRows m (s x))
abbrev TailScheme (p m s : ℕ) :=
  Fin (tailRows m s) → Rank.Index p (pointLength m s) 1
abbrev CodesT (B : Context X) (p m : ℕ) [Fact p.Prime] (s : X → ℕ) :=
  Codes B p 1 (fun x => pointLength m (s x)) (fun x => tailRows m (s x))

def paintTail {n : ℕ} (P : Certificate.Dye p m n) (q : TailScheme p m n) :=
  Screen.replace P (Screen.linearTail (pointDigits p m n) (Seven.flatten p (tailBits*m) n)
    (Rank.menu p (pointLength m n) 1) q)

theorem pos_width (m : ℕ) (w : Width B s) :
    Width B (fun x => positionLength m (s x)) :=
  (w.left (highBits*m)).add (w.left (siteBits*m))

theorem front_width (m : ℕ) (w : Width B s) :
    Width B (fun x => frontDim m (s x)) := (pos_width m w).add (.const B 1)

theorem point_width (m : ℕ) (w : Width B s) :
    Width B (fun x => pointLength m (s x)) :=
  ((pos_width m w).add (w.left (colorBits*m))).add (w.left (highBits*m))

theorem site_read (w : Width B s) {z : (x : X) → PairSite p m (s x)}
    (a : Series B (N:=s) (fun x => (z x).1))
    (b : Series B (N:=s) (fun x => (z x).2)) :
    Series B (N:=fun x => positionLength m (s x)) (fun x => siteDigits p m _ (z x)) :=
  (Window.join_series w.read a).append (Window.join_series w.read b) (w.left (highBits*m)).read

theorem point_read (w : Width B s) {z : (x : X) → Certificate.PointAxis p m (s x)}
    (h : Series B (N:=s) (fun x => points _ (z x))) :
    Series B (N:=fun x => pointLength m (s x)) (fun x => pointDigits p m _ (z x)) := by
  have v := site_read (z:=fun x => (z x).1.1) w (h.map fun z => z.1.1.1) (h.map fun z => z.1.1.2)
  have u := Window.join_series (p:=p) (d:=colorBits*m) w.read (h.map fun z => z.1.2)
  have i := Window.join_series (p:=p) (d:=highBits*m) w.read (h.map Prod.snd)
  exact (v.append u (pos_width m w).read).append i ((pos_width m w).add (w.left (colorBits*m))).read

end BOne.Emitter
