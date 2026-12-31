import BOne.JoinLookup

/-! The matching dictionary for a complete local tag. Left table
rows and the right key are computed independently. -/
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

abbrev Installed (B : Context X) (s : X → ℕ)
    (D : (x : X) → Seven.Data p m (s x)) (P : (x : X) → Certificate.Dye p m (s x))
    (d : (x : X) → ShiftWord p m J (s x)) (t : (x : X) → Tag p m (s x)) :=
  Interval.Stored B (count T d t) (fun x => depth p m (s x))
    (fun x => left T (D x) (P x) (d x) (t x)) (fun x => negative T (d x) (t x))

theorem data (h : Readable B p m s D) (k : Marked B p m s P)
    (a : Series B d) (b : Series B t) :
    Interval.Data B (count T d t) (fun x => depth p m (s x))
      (fun x => left T (D x) (P x) (d x) (t x)) (fun x => negative T (d x) (t x)) := by
  refine ⟨(h.length.left (Seven.length p m)).left keyBits,
    count_read T h.length a b,fun x => fits T (d x) (t x),?_,?_,?_⟩
  · intro Y E π e j hj
    exact Join.left_read T (i:=j) (h.pull e) (k.pull e)
      (lread T (i:=j) (h.length.pull e) (a.pull e) (b.pull e) hj)
  · intro Y E π e j hj
    exact neg_read T (i:=j) (h.length.pull e)
      (lread T (i:=j) (h.length.pull e) (a.pull e) (b.pull e) hj)
  · intro x j
    exact ⟨key_cap _,diff_cap _⟩

theorem retype {R : X → ℕ} {H : (x : X) → Fin (R x) → Prop}
    {w : X → ℕ} {u v : ∀ x, DecidablePred (H x)}
    (r : @Interval.Counts X B R w H u) : @Interval.Counts X B R w H v := by
  rw [Subsingleton.elim v u];exact r

theorem query (h : Readable B p m s D) (k : Marked B p m s P)
    (m₁ : Installed T B s D P d t) (u : RRead T B s d t v) (q : Series B (N:=s) j) :
    @Interval.Counts X B (count T d t) (fun x => depth p m (s x))
      (fun x => matchAt T (D x) (P x) (d x) (t x) (v x) (j x))
      (fun _ _ => Classical.propDecidable _) :=
  retype (m₁.counts (right_read T (j:=j) h k u q) (omitted T h.length u) fun _ => diff_cap _)

section
variable (D : Seven.Data p m n) (P : Certificate.Dye p m n)
    (d : ShiftWord p m J n) (t : Tag p m n)

def hitSet (v : Seen T d t) (j : GridSite p m n) :=
  @Interval.population _ (matchAt T D P d t v j) (fun _ => Classical.propDecidable _)
def hits (v : Seen T d t) (j : GridSite p m n) :=
  (hitSet T D P d t v j).card

end
end BOne.Join
