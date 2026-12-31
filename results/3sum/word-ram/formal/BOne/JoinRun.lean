import BOne.JoinVisit

/-! A single left dictionary pair is built at each shift and tag
and discarded after all observations have been streamed. All tags,
all shift tests, and all input ordinals have explicit clocks. -/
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
variable {M : X → ℕ} {R : (x : X) → Task T (s x) (M x)}

variable {T}
theorem Executes.tag (h : Executes T B s M D P R) (big : 400000000 ≤ digits p) (hm : 0 < m) (hn : ∀ x, 0 < s x)
    (a : Series B d) (z : Series B t) :
    Adds B (cells p m s) (fun x => tagCost T (R x) (D x) (P x) (d x) (t x)) (M:=M)
      (fun x => tagValue T (R x) (D x) (P x) (d x) (t x)) := by
  let price := fun x => Fintype.card (Seen T (d x) (t x)) +
      ∑ v, viewCost T (R x) (D x) (P x) (d x) (t x) v
  have info := data T h.input h.paint a z
  refine Adds.enlarge (S:=Interval.space (count T d t) (fun x => depth p m (s x)))
    (T:=Interval.price (count T d t) (fun x => depth p m (s x)) price)
    ?_ (fits_both T big hm hn) (fun _ => le_rfl)
  refine info.use (T:=price) h.width ?_
  intro Y E π e r
  exact (h.pull e).views (d:=fun y => d (π y)) (t:=fun y => t (π y)) r (a.pull e) (z.pull e)

theorem Executes.shift (h : Executes T B s M D P R) (big : 400000000 ≤ digits p) (hm : 0 < m) (hn : ∀ x, 0 < s x)
    (a : Series B d) :
    Adds B (cells p m s) (fun x => shiftCost T (R x) (D x) (P x) (d x)) (M:=M)
      (fun x => shiftValue T (R x) (D x) (P x) (d x)) := by
  have jobs : Deposit.All B s (cells p m s) (M:=M)
      (fun x => tagCost T (R x) (D x) (P x) (d x))
      (fun x => tagValue T (R x) (D x) (P x) (d x)) := by
    intro Y E π e t ht
    exact (h.pull e).tag big hm (fun _ => hn _) (a.pull e) ht
  exact jobs.sum h.input.length

theorem Executes.run (h : Executes T B s M D P R) (big : 400000000 ≤ digits p) (hm : 0 < m) (hn : ∀ x, 0 < s x)
    (g : Access B s (fun x => Names.gain T.g (b*s x))) :
    Adds B (cells p m s) (fun x => totalCost T (R x) (D x) (P x)) (M:=M)
      (fun x => totalValue T (R x) (D x) (P x)) := by
  have jobs : Deposit.All B s (cells p m s) (M:=M)
      (fun x => shiftCost T (R x) (D x) (P x))
      (fun x => shiftValue T (R x) (D x) (P x)) := by
    intro Y E π e d hd
    exact (h.pull e).shift big hm (fun _ => hn _) hd
  refine jobs.filter h.input.length (fun x => T.Active (s x)) ?_
  intro Y E π e d hd
  exact active T (h.input.length.pull e) (g.pull e) hd

theorem counts (T : Certificate p m J b) (h : Readable B p m s D) (u : Marked B p m s P) :
    Executes T B s (fun _ => 1) D P (fun x => countTask T (D x) (P x)) := by
  refine ⟨h,u,.const B 1,?_⟩
  intro Y E π e d t v j dict hv hj
  have ord := query T (d:=d) (t:=t) (v:=v) (j:=j) (h.pull e) (u.pull e) dict hv hj
  exact constant_one (@Interval.Counts.number _ _ _ _ _ (fun _ _ => Classical.propDecidable _) ord)

end BOne.Join
