module

public import OFT.Scene
public import OFT.Leaves

/-! Build the four branch simulations on a common physical agent.
Comparisons are made in real time on the fixed job set. -/
@[expose] public section

noncomputable section
namespace OFT.Pair.Scene
open Role Test
open scoped Classical

variable {ι : Type} [Fintype ι] (F : Scene ι) (P : Agent ι)
  {p : Test}

def value (p : Test) := F.served P initial Y p.t
def table (p : Test) (a b : Bool) := (Round.mk p a b).offer

def post (p : Test) : Service := fun a b i t =>
  F.served P (table p a b) i (p.t+t) - F.served P (table p a b) i p.t

theorem prepare : ∃ p : Test, p.Margin (F.value P p) :=
  Test.select (F.served P initial Y) (F.start P initial Y (t:=0) le_rfl)
    (F.mono P initial Y) (F.speed P initial Y)

theorem initial_x (p : Test) : F.served P initial X p.t ≤ p.t-F.value P p := by
  have h := F.cap P initial p.nt.nn
  rw [F.start P initial X (t:=0) le_rfl,F.start P initial Y (t:=0) le_rfl,
    F.start P initial Z (t:=0) (by change (0:ℝ) ≤ 400; norm_num)] at h
  unfold value;linarith [F.nn P initial Z p.t]

theorem unchanged_at (mg : p.Margin (F.value P p)) (a b : Bool) (i : Role) :
    F.served P (table p a b) i p.t = F.served P initial i p.t := by
  symm
  apply F.replay P _ i
  intro j
  cases j with
  | X =>
    left
    refine ⟨⟨rfl,rfl,rfl⟩,?_⟩
    change 235 = Xsize p.big ∨ _ < 235 ∧ _ < Xsize p.big
    cases h : p.big with
    | true => exact Or.inl rfl
    | false =>
      have hx := (F.initial_x P p).trans_lt (mg.A h)
      exact Or.inr ⟨hx.trans (by norm_num),hx⟩
  | Y =>
    left
    refine ⟨⟨rfl,rfl,rfl⟩,Or.inr ?_⟩
    change F.value P p < 180 ∧ F.value P p < Ysize a
    have h := mg.before
    unfold Ysize;split <;> constructor <;> linarith
  | Z =>
    right
    exact ⟨by change p.t ≤ 400;linarith [p.endpt,p.zp,p.nc.nn],le_rfl⟩

theorem before_y (mg : p.Margin (F.value P p)) (a b : Bool) :
    F.served P (table p a b) Y p.t = F.value P p := F.unchanged_at P mg a b Y

theorem before_z (p : Test) (a b : Bool) :
    F.served P (table p a b) Z p.t = 0 := F.start P _ _ le_rfl

theorem transfer (mg : p.Margin (F.value P p)) (a b : Bool) (t : ℝ)
    (hy : a = false → F.post P p true true Y t < r (F.value P p))
    (hz : b = false → F.post P p true true Z t < p.z) (i : Role) :
    F.post P p a b i t = F.post P p true true i t := by
  have he : F.served P (table p true true) i (p.t+t) = F.served P (table p a b) i (p.t+t) := by
    apply F.replay P _ i
    intro j
    cases j with
    | X => exact Or.inl ⟨⟨rfl,rfl,rfl⟩,Or.inl rfl⟩
    | Y =>
      refine Or.inl ⟨⟨rfl,rfl,rfl⟩,?_⟩
      cases a with
      | true => exact Or.inl rfl
      | false =>
        have hh := hy rfl
        rw [post,F.before_y P mg,r] at hh
        change 180 = (100:ℝ) ∨ _ < 180 ∧ _ < 100
        right;constructor <;> linarith
    | Z =>
      refine Or.inl ⟨⟨rfl,rfl,rfl⟩,?_⟩
      cases b with
      | true => exact Or.inl rfl
      | false =>
        have hh := hz rfl
        rw [post,F.before_z P,sub_zero] at hh
        exact Or.inr ⟨hh.trans (by change p.z < 2*p.z; linarith [p.zp]),hh⟩
  rw [post,post,he,F.unchanged_at P mg a b,F.unchanged_at P mg true true]

theorem trial (mg : p.Margin (F.value P p)) : Trial p (F.value P p) (F.post P p) := by
  refine ⟨mg,?_,?_,?_,?_⟩
  · intro a b i t ht
    exact sub_nonneg.mpr (F.mono _ _ _ (le_add_of_nonneg_right ht))
  · intro a b i u v h
    exact sub_le_sub_right (F.mono _ _ _ (add_le_add le_rfl h)) _
  · intro a b t ht
    have h := F.cap P (table p a b) (le_add_of_nonneg_right (a:=p.t) ht)
    rwa [add_sub_cancel_left] at h
  · exact fun a b t _ => F.transfer P mg a b t

theorem win : ∃ b : Round, ∀ i, 1/2 ≤ b.amount i - F.served P b.offer i b.dur := by
  obtain ⟨p,mg⟩ := F.prepare P
  obtain ⟨a,b,h⟩ := (F.trial P mg).L4
  let w : Round := ⟨p,a,b⟩
  refine ⟨w,?_⟩
  have hx := (F.unchanged_at P mg a b X).le.trans (F.initial_x P p)
  obtain ⟨h1,h2,h3⟩ := h
  rw [post] at h1
  rw [post,F.before_y P mg] at h2
  rw [post,F.before_z P] at h3
  unfold x at h1
  intro i
  cases i with
  | X =>
    change (1:ℝ)/2 ≤ Xsize p.big - F.served P (table p a b) X (p.t+w.span)
    unfold w;linarith
  | Y =>
    change (1:ℝ)/2 ≤ Ysize a - F.served P (table p a b) Y (p.t+w.span)
    unfold w;linarith
  | Z =>
    change (1:ℝ)/2 ≤ zSize p.z b - F.served P (table p a b) Z (p.t+w.span)
    unfold w;linarith

theorem force_round : ∃ b : Round, ∀ i,
    F.s/2 ≤ (F.zoom (b.offer i)).p - (P.run (F.patch b.offer)).y (F.key i) (F.time b.dur) := by
  obtain ⟨b,h⟩ := F.win P
  refine ⟨b,fun i => ?_⟩
  have he := h i
  rw [served] at he
  have hh := (div_le_iff₀ F.pos).mp (le_sub_comm.mp he)
  rw [Zoom.zoom_size,Round.offer_p]
  linarith

end OFT.Pair.Scene
