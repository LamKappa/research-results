import BOne.Selector

/-! Interface between the array emitter and the W1 row-selector
instruction tree. The common job includes the actual masks, live labels,
input tape and storage. Only the high/position trial and colour trial
branches are needed, with different handling of unmerged keys. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 12288
set_option maxHeartbeats 800000
noncomputable section
namespace BOne.Physical.Task
open Word3 Word3.Ram Word3.Rank Word3.Rank.Deploy BOne.Preview
variable {p m k B κ g q a b c phase K w time : ℕ} [hp : Fact p.Prime]
variable (T : BOne.Physical.Task p m k B κ g q)
variable (R : Size.Engine p m T.s)

def PanelRun (P : Plan p T.job.dim a (b+c)) (phase : ℕ) (F : Respond p a)
    (K w time : ℕ) (code : Code) :=
  ∀ (f g : ℤ → ℤ) (u : Store), T.job.Panel b c P phase T.job.weights (T.job.work a) f g u →
    Ram.Fits w u →
    ∃ y t, Run (T.x.tape T.n) (inputWords T.n) (T.z^span) w code u y t ∧ t ≤ time ∧
      (∀ i ∈ Collision.primaries T.x.C, ∀ e : Dig p a,
        y (T.job.work a+K+i.val*p^T.job.h+(Numbering.labels p a e).val) =
          F (T.x.C i) e f g) ∧
      T.job.intact u y ∧ (∀ i, T.job.tmp ≤ i → i < T.job.work a → y i = u i)

theorem paid_panel {src : Store} {P : Plan p T.job.dim a (b+c)} {code : Code}
    {F : Respond p a} {j : ℕ}
    (h : T.PanelRun (b:=b) (c:=c) P phase F K w time code)
    (e : ∀ z ∈ T.job.D.target, ∀ u f g, F z u f g = sumAt T.job.D P z u f g) :
    T.job.Emit src (T.x.tape T.n) (inputWords T.n) (T.z^span) w K code time phase j b c P := by
  intro f g m _ _ h1 h2
  obtain ⟨y,t,r,x,l,hI,hv⟩ := h f g m h1 h2
  refine ⟨_,_,r,x,?_,hI,hv⟩
  intro i hi u
  exact (l i hi u).trans (e _ (Grouped.key_mem T.x.C i) _ _ _)

structure Panels (K w time : ℕ) (code : Code) : Prop where
  pos : ∀ {a b : ℕ} (P : Plan p T.job.dim a (b+0)) {phase : ℕ}, phase ≤ 1 →
    ∀ (ha : a ≤ Size.high m T.s) (hb : b ≤ Size.middle m T.s),
    T.PanelRun (b:=b) (c:=0) P phase
      (early T.job.D P R (stretch p m T.s ha hb)) K w time code
  tint : ∀ {c : ℕ} (P : Prefix p T.job.dim m T.s c) (hc : c ≤ Size.rest m T.s),
    Bounds T.job.D P (dense p m T.s hc) (p^k) →
    T.PanelRun (b:=Size.middle m T.s) (c:=c) P 2
      (late T.job.D P R (dense p m T.s hc) (p^k)) K w time code

theorem supplied {src : Store} {emit : Code} (he : Size.Exact R)
    (f : T.Panels R K w time emit) : T.Paid src w K emit time := by
  have hs : Small T.job.D m T.s k := ⟨T.ready.buckets T.c⟩
  constructor
  · exact T.paid_panel (f.pos (b:=0) T.job.blankPlan (by decide : 0 ≤ 1) (Nat.zero_le _)
      (Nat.zero_le _)) fun z _ => early_ok _ _ R _ he rfl z
  · intro i hi j _ P _
    exact T.paid_panel (f.pos (b:=0) (P.highStep (T.job.row j)) (by decide : 0 ≤ 1)
      hi (Nat.zero_le _)) fun z _ => early_ok _ _ R _ he rfl z
  · intro i hi j _ P _
    exact T.paid_panel (f.pos (b:=i+1) (P.lowStep (T.job.row j)) le_rfl le_rfl hi)
      fun z _ => early_ok _ _ R _ he rfl z
  · intro i hi j _ Q _
    have hn := prefix_extends T.job.D T.blank k m T.s i
    have hv := trial_extends T.job.D hn (T.job.row j)
    have hb := small_preserved T.job.D hs (show i+1 ≤ Size.rest m T.s from hi) hv
    exact T.paid_panel (f.tint (c:=i+1) (Q.1.lowStep (T.job.row j)) hi hb)
      fun z hz u f g => (late_ok _ _ R _ he hb z hz u f g).1

end BOne.Physical.Task
