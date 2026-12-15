import Evidence.ControlBatch

namespace MinPlus.Control
open Frame Scalar
noncomputable section

/-- The address and the signed magnitude are separately charged.
The four trailing units allow a sign wire, a load and a comparison. -/
def signedRead (v : Table Int) (i : Nat) : Run Int :=
  let r := rd v i
  ⟨r, (lit i).len + (lit r.natAbs).len + 4⟩

def ask (e : Engine) (f : Frame) (t : Nat) (P : Anchors) (x y : Nat) : Run (Table Int) :=
  let z := flags f x y
  let c := zeros f
  let a := batch e f (t+1) f.d P z.val c.val
  ⟨a.val,z.cost+c.cost+a.cost⟩

def chooseCell (f : Frame) (A B C D : Table Int) (i : Nat) : Run (Nat × Nat) :=
  let a := signedRead A i
  let b := signedRead B i
  let c := signedRead C i
  let d := signedRead D i
  record f (Diag.choose a.val b.val c.val d.val) (a.cost+b.cost+c.cost+d.cost+20)

def classify (e : Engine) (f : Frame) (t : Nat) (P : Anchors) : Run Choices :=
  let a := ask e f t P 0 0
  let b := ask e f t P 0 1
  let c := ask e f t P 1 0
  let d := ask e f t P 1 1
  let z := tab f (chooseCell f a.val b.val c.val d.val)
  ⟨z.val,a.cost+b.cost+c.cost+d.cost+z.cost+unit f⟩

def doubleCell (f : Frame) (C : Anchors) (i : Nat) : Run Nat :=
  let r := (lit 2).times ((lit i).load (rd C))
  record f r.data r.len

def stepCell (f : Frame) (C : Anchors) (A : Table Int) (i : Nat) : Run Nat :=
  let c := (lit i).load (rd C)
  let r := signedRead A i
  record f (Diag.step c.data r.val) (c.len+r.cost+10)

def locate (e : Engine) (f : Frame) (t : Nat) (P : Anchors) (Z : Choices) :
    Nat → Anchors → Run Anchors
  | 0, C => ⟨C,unit f⟩
  | h+1, C =>
    let d := tab f (doubleCell f C)
    let a := batch e f (t+1) h P Z d.val
    let s := tab f (stepCell f C a.val)
    let r := locate e f t P Z h s.val
    ⟨r.val,unit f+d.cost+a.cost+s.cost+r.cost⟩

def loop (e : Engine) (f : Frame) : Nat → Anchors → Run Anchors
  | 0, P => ⟨P,unit f⟩
  | t+1, P =>
    let z := classify e f t P
    let i := zeros f
    let l := locate e f t P z.val f.d i.val
    let r := loop e f t l.val
    ⟨r.val,unit f+z.cost+i.cost+l.cost+r.cost⟩

def perRound (p : Nat → Nat → Nat) (f : Frame) :=
  4*price p f + 34*sweep f + f.d*(price p f+7*sweep f)

theorem zeros_val (f : Frame) : (zeros f).val = f.zeroes := tab_val _ _

theorem zeros_cost (f : Frame) : (zeros f).cost ≤ 3*sweep f := by
  apply tab_cost; intro _ _
  exact charge _ _ (by have := lane_big f; omega)

variable {f : Frame} {e : Engine} {p : Nat → Nat → Nat}
  {P C : Anchors} {Z : Choices} {i t h : Nat}
  (hE : Contract e p) (hf : f.Good)
include hf

theorem signed_cost {v : Table Int} (hi : i < f.n)
    (hv : 0 ≤ rd v i ∧ rd v i ≤ f.b) :
    (signedRead v i).cost ≤ 3*lane f := by
  have h1 := little hf (i:=i) (by omega)
  have hb := b_le f
  have h2 := little hf (i:=(rd v i).natAbs) (by omega)
  have := lane_big f
  unfold signedRead
  dsimp only; omega

theorem double_cost (hs : f.active t P Z (h+1) C) (hi : i < f.n) :
    (doubleCell f C i).cost ≤ unit f := by
  unfold doubleCell; apply charge
  have hi' := little hf (i:=i) (by omega)
  have hn := one f
  have h2 := little hf (i:=2) (by omega)
  have hc := (hs i hi).lt
  have hb := b_le f
  have hr := little hf (i:=rd C i) (by omega)
  have := lane_big f
  simp only [times_len, load_len, Scalar.lit] at *
  omega

theorem step_cost (hs : f.active t P Z (h+1) C) (hi : i < f.n) :
    (stepCell f C (f.batch (t+1) h P Z (f.twice C)).val i).cost ≤ unit f := by
  unfold stepCell; apply charge
  have hi' := little hf (i:=i) (by omega)
  have hc := (hs i hi).lt
  have hb := b_le f
  have hr := little hf (i:=rd C i) (by omega)
  have hs' := signed_cost hf hi (bounded_reply hf (twice_safe hf hs) (t+1) h hi)
  have := lane_big f
  simp only [load_len, Scalar.lit] at *
  omega

theorem choice_cost (hp : f.optimal (t+1) P) (hi : i < f.n) :
    (chooseCell f (f.ask t P 0 0).val (f.ask t P 0 1).val
       (f.ask t P 1 0).val (f.ask t P 1 1).val i).cost ≤ unit f := by
  unfold chooseCell; apply charge
  have hxy : ∀ x y : Nat, x < 2 → y < 2 →
      (signedRead (f.ask t P x y).val i).cost ≤ 3*lane f :=
    fun _ _ hx hy => signed_cost hf hi (bounded_reply hf (allsafe hf hp hx hy) _ _ hi)
  have a := hxy 0 0 (by decide) (by decide)
  have b := hxy 0 1 (by decide) (by decide)
  have c := hxy 1 0 (by decide) (by decide)
  have d := hxy 1 1 (by decide) (by decide)
  have := lane_big f
  omega

include hE

theorem classify_run (hp : f.optimal (t+1) P) (ht : t+1 ≤ f.w) :
    (classify e f t P).val = (f.classify t P).val ∧
    (classify e f t P).cost ≤ 4*price p f + 28*sweep f := by
  have run : ∀ x y : Nat, x < 2 → y < 2 →
      (ask e f t P x y).val = (f.ask t P x y).val ∧
      (ask e f t P x y).cost ≤ 6*sweep f+price p f :=
    fun _ _ hx hy => ask_run hE hf hp ht hx hy
  obtain ⟨ea,ha⟩ := run 0 0 (by decide) (by decide)
  obtain ⟨eb,hb⟩ := run 0 1 (by decide) (by decide)
  obtain ⟨ec,hc⟩ := run 1 0 (by decide) (by decide)
  obtain ⟨ed,hd⟩ := run 1 1 (by decide) (by decide)
  simp only [classify, ea,eb,ec,ed]
  constructor
  · rw [tab_val]; rfl
  · have he := tab_cost (f:=f)
      (body:=chooseCell f (f.ask t P 0 0).val (f.ask t P 0 1).val
        (f.ask t P 1 0).val (f.ask t P 1 1).val) (fun _ hi => choice_cost hf hp hi)
    have := unit_le f
    omega

theorem locate_run (hs : f.active t P Z h C) (ht : t+1 ≤ f.w) (hd : h ≤ f.d) :
    (locate e f t P Z h C).val = (f.locate t P Z h C).val ∧
    (locate e f t P Z h C).cost ≤ unit f + h*(price p f+7*sweep f) := by
  induction h generalizing C with
  | zero => simp [locate, Frame.locate]
  | succ h ih =>
    let a := f.batch (t+1) h P Z (f.twice C)
    let C' := build f.n (fun i => Diag.step (rd C i) (rd a.val i))
    have safe := twice_safe hf hs
    have hdv : (tab f (doubleCell f C)).val = f.twice C := tab_val _ _
    have hdc := tab_cost (body:=doubleCell f C) (fun _ hi => double_cost hf hs hi)
    obtain ⟨hav,hac⟩ := batch_run hE hf safe ht (show h ≤ f.d by omega)
    have hsv : (tab f (stepCell f C a.val)).val = C' := tab_val _ _
    have hsc := tab_cost (body:=stepCell f C a.val) (fun _ hi => step_cost hf hs hi)
    unfold a at hsc
    have hn : f.active t P Z h C' := by
      intro i hi
      dsimp only [C',a]
      rw [get_build hi,read_digit hf safe _ _ hi,Frame.twice,get_build hi]
      exact Diag.descend (hs i hi)
    obtain ⟨ev,ec⟩ := ih hn (by omega)
    rw [locate,Frame.locate,Nat.succ_mul h]
    dsimp only
    rw [hdv,hav,hsv,ev]
    have := unit_le f
    exact ⟨rfl,by omega⟩

theorem loop_run (hp : f.optimal t P) (ht : t ≤ f.w) :
    (loop e f t P).val = (f.loop t P).val ∧
    (loop e f t P).cost ≤ unit f + t*perRound p f := by
  induction t generalizing P with
  | zero => simp [loop,Frame.loop]
  | succ t ih =>
    obtain ⟨hz,_⟩ := classify_ok hf hp
    obtain ⟨hl,_⟩ := locate_ok hf hz
    obtain ⟨ev,ec⟩ := ih hl (by omega)
    obtain ⟨zv,zc⟩ := classify_run hE hf hp ht
    obtain ⟨lv,lc⟩ := locate_run hE hf hz ht (Nat.le_refl _)
    rw [loop,Frame.loop,Nat.succ_mul t]
    dsimp only
    rw [zv,zeros_val,lv,ev]
    have := unit_le f
    have hzero := zeros_cost f
    unfold perRound at *
    exact ⟨rfl,by omega⟩

end
end MinPlus.Control
