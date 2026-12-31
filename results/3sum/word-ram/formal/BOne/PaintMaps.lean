import BOne.MenuSites

/-! Read both chosen maps, including the affine constant on the
front side. Input digits are always placed in the position order
used for the two rank menus. -/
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

variable {q : (x : X) → TailScheme p m (s x)}

theorem affine_at (w : Width B s) (u : CodesF B p m s r)
    {z : (x : X) → PairSite p m (s x)}
    (a : Series B (N:=s) (fun x => (z x).1)) (b : Series B (N:=s) (fun x => (z x).2)) :
    Series B (N:=s) (fun x => Menu.values (Seven.flatten p (colorBits*m) _)
      (evaluator p m (s x)) (r x) (z x)) := by
  have t := extra (site_read (z:=z) w a b)
  exact Window.split_series w.read (u.vector (front_width m w) t)

theorem from_front (w : Width B s) (u : CodesF B p m s r) :
    FrontMap B p m s (fun x => paintFront (r x)) := by
  have off := affine_at (z:=fun _ => 0) w u (zeros _ _) (zeros _ _)
  refine ⟨off,?_⟩
  intro Y G π e z a b
  exact (affine_at (z:=z) (w.pull e) (u.pull e) a b).zip (off.pull e) (·-·)

theorem before_tail (w : Width B s) (u : CodesF B p m s r) :
    Marked B p m s (fun x => paintFront (r x)) :=
  ⟨from_front w u,fun _ _ _ => zeros _ _⟩

theorem from_tail (w : Width B s) (u : FrontMap B p m s P) (v : CodesT B p m s q) :
    Marked B p m s (fun x => paintTail (P x) (q x)) := by
  refine ⟨⟨u.offset,fun i => u.linear i⟩,?_⟩
  intro Y G π e z h
  have d := w.pull e
  exact Window.split_series d.read ((v.pull e).vector (point_width m d) (point_read (z:=z) d h))

end BOne.Emitter
