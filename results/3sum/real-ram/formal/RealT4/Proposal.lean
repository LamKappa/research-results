import RealT4.DegreeMethod

noncomputable section
namespace RealT4.Det
open RealT4.Board RealT4.Ordered

abbrev Focus := Calibrated × Pt
def focus (h : ℕ) (g : Grid) (a b : Axis) (r : Window) : Focus :=
  let w := calib g a b r
  (w,heavy h g a r w.2)
def Ready (g : Grid) (a : Axis) (w : Focus) :=
  configured g a w.1 ∧ fine (side g) w.2 ∧
    (0 < count g w.1.1.1 → w.2 ∈ members g w.1.1.1)

variable {h : ℕ} {g : Grid} {r : Window} {a b : Axis} {w : Focus}

theorem focus_ready (v : OK g a r) (hb : Book (arms g a) b) (cap : area g < 2^h) :
    Ready g a (focus h g a b r) :=
  ⟨calibrated v hb,heavy_fine v h _,fun hp => (heavy_ok (choose_scale v hb hp) cap).1⟩

def subWindow (w : Focus) (f : Bool) := trim w.1.1.1 f (actual w.2)

theorem sub_ok (hr : Ready g a w) (f : Bool) : OK g a (subWindow w f) :=
  trim_ok hr.1.1.1 f (cert_real _ _ hr.2.1)

theorem long_iff (hr : Ready g a w) (f : Bool) :
    long w.1.1.2 (count g (subWindow w f)) ↔
    long (count g w.1.1.1) (tail g w.1.1.1 f (val g w.1.1.1 w.2)) := by
  rw [hr.1.1.2]
  by_cases hp : 0<count g w.1.1.1
  · obtain ⟨_,hl,hu⟩ := member.mp (hr.2.2 hp)
    rw [subWindow,trim_count g _ (actual w.2) f hl hu]
    rfl
  · simp [long,Nat.eq_zero_of_not_pos hp]

def signedChoice (g : Grid) (w : Focus) : Bool × Bool :=
  (moves g w.1.1.1 w.2,direction g w.1.1.1 w.2)
def directFrom (n : ℕ) (sizes : Pt) : Bool × Bool :=
  (decide (long n sizes.1) || decide (long n sizes.2),decide (long n sizes.1))
def tailSizes (g : Grid) (w : Focus) : Pt :=
  (count g (subWindow w true),count g (subWindow w false))

theorem from_sizes (hr : Ready g a w) :
    directFrom w.1.1.2 (tailSizes g w) = signedChoice g w := by
  have he : ∀ f, decide (long w.1.1.2 (count g (subWindow w f))) =
      decide (long (count g w.1.1.1) (tail g w.1.1.1 f (val g w.1.1.1 w.2))) := by
    intro f;apply Bool.eq_iff_iff.mpr
    exact (decide_eq_true_iff.trans ((long_iff hr f).trans decide_eq_true_iff.symm))
  exact congrArg₂ (fun a b : Bool => (a || b,a)) (he true) (he false)

def probe (g : Grid) (w : Focus) : Explore :=
  ((w.1.1.1.1,w.2),(signedChoice g w).2,w.1.2)

def propose (h : ℕ) (g : Grid) (a : Axis) (w : Focus) : Mark :=
  splitPoint h g a w.1.1.1 w.2 w.1.2

end RealT4.Det

namespace RealT4.Circuit
open RealT4.Machine RealT4.Board RealT4.Det

variable {I X A : Type} [Fmt X] [Fmt A] {C : Context I X} {g : I → Grid}
  {xs : I → List A} {ws : I → List Focus}

def Eval.trim {r : I → Window} {e : I → Mark} (w : Eval C r) (f : Bool) (x : Eval C e) :
    Eval C (fun i => Det.trim (r i) f (e i)) := by
  cases f
  · exact w.left.both (w.right.left.both x)
  · exact w.left.both (x.both w.right.right)

def Eval.long {p q : I → ℕ} (x : Eval C p) (y : Eval C q) :
    Eval C (fun i => decide (Det.long (p i) (q i))) :=
  ((C.const factor).mul (x.sub y)).lt x

def Eval.direction {n : I → ℕ} {s : I → Pt} (p : Eval C n) (l : Eval C s) :
    Eval C (fun i => directFrom (n i) (s i)) :=
  let a := p.long l.left
  (a.or (p.long l.right)).both a

def Dual.focusBatch (v : Dual C g) (cap : ∀ i, area (g i)<2^C.level i)
    (f : Batch C xs)
    (q : I → A → Window) (gen : Eval f.eval.items (fun p => q p.val.1 p.val.2))
    (ok : ∀ i, ∀ z ∈ xs i, OK (g i) (v.delta.ref i) (q i z)) :
    Batch C (fun i => (xs i).map (fun z =>
      focus (C.level i) (g i) (v.delta.ref i) (v.catalog.ref i) (q i z))) := by
  let cal := fun i z => calib (g i) (v.delta.ref i) (v.catalog.ref i) (q i z)
  let s := v.calibrate f q gen ok
  have hv : ∀ i, ∀ z ∈ (xs i).map (cal i), configured (g i) (v.delta.ref i) z := by
    intro i z hz
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
    exact calibrated (ok _ _ hy) (v.catalog.book _)
  let hits := v.findHeavy cap s (fun _ z => z) s.eval.items.use.right hv
  let pick := fun i z => heavy (C.level i) (g i) (v.delta.ref i) (q i z) (cal i z).2
  let chosen := hits.change (zs:=fun i => (xs i).map (pick i))
    (fun i => by rw [List.map_map];rfl)
  exact Batch.zipWith (u:=cal) (v:=pick) xs s chosen (View.pointZero C)

def Dual.tails (v : Dual C g) (f : Batch C ws)
    (ok : ∀ i, ∀ z ∈ ws i, Ready (g i) (v.delta.ref i) z) :
    Batch C (fun i => (ws i).map (tailSizes (g i))) := by
  let a := f.eval.items.use.right
  let x := a.right.actual (v.toView.localAt f).δ
  let sub := fun b => v.size f (fun _ z => subWindow z b) (a.left.left.left.trim b x)
    (fun i z hz => sub_ok (ok i z hz) b)
  exact Batch.zipWith (u:=fun i z => Det.count (g i) (subWindow z true))
    (v:=fun i z => Det.count (g i) (subWindow z false)) ws (sub true) (sub false) (C.const 0)

def Dual.directions (v : Dual C g) (f : Batch C ws)
    (ok : ∀ i, ∀ z ∈ ws i, Ready (g i) (v.delta.ref i) z) :
    Batch C (fun i => (ws i).map (signedChoice (g i))) := by
  let res := v.tails f ok
  let add := f.attach (fun i => tailSizes (g i)) res (View.pointZero C)
  let z := add.eval.items.use.right
  let answers := add.map (fun _ p => directFrom p.1.1.1.2 p.2) (z.left.left.left.right.direction z.right)
  refine answers.change ?_
  intro i;rw [List.map_map]
  exact List.map_congr_left (fun y hy => from_sizes (ok _ _ hy))

end RealT4.Circuit
