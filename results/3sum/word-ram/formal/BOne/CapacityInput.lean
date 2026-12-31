import BOne.LocalCall

/-! Turn the selector's bucket estimate into the bound on packed sites
that will be used to materialize the two source arrays and target list. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
open scoped Classical
namespace BOne.Window
open Word3 Finset Word3.Rank BOne.Preview
variable {κ p m k w U l : ℕ} [Fact p.Prime] {T : Setup.Rig κ p m k}

private theorem size_of_image {A B : Type} [DecidableEq A] [DecidableEq B]
    (s : Finset ℤ) (f : ℤ → A) (y : A → B) (K : ℕ)
    (h : ∀ t, (fiber s (y ∘ f) t).card ≤ K) (u : A) :
    (fiber s f u).card ≤ K := by
  apply le_trans _ (h (y u))
  apply card_le_card
  intro i hi
  obtain ⟨e,q⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨e,congrArg y q⟩

variable (x : Original p m κ w)
theorem tint_small (hl : l ≤ Size.rest m x.s)
    (P : Prefix p x.job.dim m x.s l)
    (b : Bounds x.job.D P (dense p m x.s hl) (p^Size.order)) :
    Small x (a:=Size.high m x.s) (b:=Size.middle m x.s) (c:=l) P := by
  apply Or.inr
  dsimp only
  intro u
  let D := x.job.D
  let proj := fun v => (P.high v,middleMap (Size.middle m x.s) l P v)
  let M := Size.mapPosition p m x.s
  exact ⟨size_of_image D.left (proj ∘ D.x) M _ b.a u,
    size_of_image D.right (proj ∘ D.y) M _ b.b u,
    size_of_image D.target (proj ∘ D.z) M _ b.c u⟩

theorem last_small :
    Small x (a:=x.job.h) (b:=x.job.l) (c:=x.job.t) x.final := by
  have h : Preview.Small x.job.D m x.s Size.order := ⟨x.ready.buckets x.c⟩
  have e := prefix_extends x.job.D x.blank Size.order m x.s (Size.rest m x.s)
  exact tint_small x le_rfl _ (small_preserved x.job.D h le_rfl e)

theorem fixed_small (u : Setup.Data T w) (q : Main.Mask u) :
    Small (u.turn q) (a:=(Main.J u q).h) (b:=(Main.J u q).l) (c:=(Main.J u q).t)
      (Main.selected u q) := by
  rw [Main.expanded]
  exact last_small (u.turn q)

theorem rounded (u : Setup.Data T w) (q : Main.Mask u) :
    (u.turn q).s = Size.blocks p m k Size.invSlack (u.turn q).n := rfl

theorem transient {a K v : ℕ} (r : x.Ready K v) (h : a ≤ x.job.h) :
    x.job.work a + (K + x.z^Physical.Task.reserved) ≤ x.z^Physical.Task.span := by
  have e := r.area.placed
  apply le_trans _ e
  exact Nat.add_le_add (Rank.Deploy.Job.work_le x.valid h) (Nat.add_le_add_right (Nat.le_add_right ..) _)

theorem small_zip {a s : ℕ} (h : a ≤ s) (hs : s ≤ (x.n+2)^2) :
    a ≤ (x.n+2)^4 := h.trans (hs.trans (Ram.raised (Ram.size_two _) (by decide)))

end BOne.Window
