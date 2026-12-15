import MinPlus.Batch
namespace MinPlus.Frame
noncomputable section
variable (f : Frame)

def ask (t : ℕ) (P : Anchors) (x y : ℕ) :=
  f.batch (t+1) f.d P (f.fill x y) f.zeroes

def classify (t : ℕ) (P : Anchors) : Run Choices :=
  let a := f.ask t P 0 0
  let b := f.ask t P 0 1
  let c := f.ask t P 1 0
  let d := f.ask t P 1 1
  ⟨build f.n (fun o => Diag.choose (rd a.val o) (rd b.val o) (rd c.val o) (rd d.val o)),
    a.cost+b.cost+c.cost+d.cost+10*f.scan⟩

def twice (C : Anchors) := build f.n fun o => 2*rd C o

def locate (t : ℕ) (P : Anchors) (Z : Choices) : ℕ → Anchors → Run Anchors
  | 0, C => ⟨C,f.scan⟩
  | h+1, C =>
    let a := f.batch (t+1) h P Z (f.twice C)
    let l := locate t P Z h (build f.n (fun o => Diag.step (rd C o) (rd a.val o)))
    ⟨l.val,a.cost+3*f.scan+l.cost⟩

def active (t : ℕ) (P : Anchors) (Z : Choices) (h : ℕ) (C : Anchors) :=
  ∀ o, o < f.n → Diag.Inv (f.U (o%f.b)) (f.V (o/f.b) (o%f.b)) f.b t
    (rd P o) (rd Z o).1 (rd Z o).2 h (rd C o)

def loop : ℕ → Anchors → Run Anchors
  | 0, P => ⟨P,f.scan⟩
  | t+1, P =>
    let z := f.classify t P
    let l := f.locate t P z.val f.d f.zeroes
    let r := loop t l.val
    ⟨r.val,z.cost + l.cost + 2*f.scan + r.cost⟩

def roundPrice := 4*f.budget + 13*f.scan + f.d*(f.budget+3*f.scan)

variable {f} (hf : f.Good) {t h : ℕ} {P C : Anchors} {Z : Choices}
include hf
theorem asked (hp : f.optimal (t+1) P) {x y : ℕ} (hx : x < 2) (hy : y < 2) :
    (f.ask t P x y).cost ≤ f.budget ∧ ∀ o, o < f.n →
    rd (f.ask t P x y).val o =
      Diag.count (f.U (o%f.b)) (f.V (o/f.b) (o%f.b)) f.b t (rd P o) x y f.d 0 := by
  have hs := allsafe hf hp hx hy
  refine ⟨cost_batch hf hs _ _,fun o ho => ?_⟩
  rw [ask,read_digit hf hs t f.d ho,fill,zeroes,get_build ho,get_build ho]

theorem classify_ok (hp : f.optimal (t+1) P) :
    f.active t P (f.classify t P).val f.d f.zeroes ∧
    (f.classify t P).cost ≤ 4*f.budget + 10*f.scan := by
  have e := (by decide : 0 < 2)
  have u := (by decide : 1 < 2)
  obtain ⟨ha,ea⟩ := asked hf hp e e
  obtain ⟨hb,eb⟩ := asked hf hp e u
  obtain ⟨hc,ec⟩ := asked hf hp u e
  obtain ⟨hd,ed⟩ := asked hf hp u u
  constructor
  · intro o ho
    simp only [classify,zeroes,get_build ho,ea o ho,eb o ho,ec o ho,ed o ho]
    exact Diag.start (Nat.le_refl _) (hp o ho)
  · simp only [classify]; omega

theorem twice_safe (hs : f.active t P Z (h+1) C) : f.Safe P Z (f.twice C) := by
  intro o ho
  have hi := hs o ho
  have hh := hi.lt
  obtain ⟨hP,i,hit,_⟩ := hi
  rw [twice,get_build ho]
  refine ⟨hP.1,?_,?_,?_⟩
  · rw [← hit.2.2.1]; omega
  · rw [← hit.2.2.2.1]; omega
  · have := roomR hf; have := f.bn; omega

theorem locate_ok (hs : f.active t P Z h C) :
    f.optimal t (f.locate t P Z h C).val ∧
    (f.locate t P Z h C).cost ≤ f.scan + h*(f.budget+3*f.scan) := by
  induction h generalizing C with
  | zero =>
    rw [locate]
    exact ⟨fun o ho => Diag.finish (hs o ho),by simp⟩
  | succ h ih =>
    let a := f.batch (t+1) h P Z (f.twice C)
    let C' := build f.n (fun o => Diag.step (rd C o) (rd a.val o))
    have safe := twice_safe hf hs
    have ha := cost_batch hf safe (t+1) h
    have hn : f.active t P Z h C' := by
      intro o ho
      dsimp only [C',a]
      rw [get_build ho,read_digit hf safe _ _ ho,twice,get_build ho]
      exact Diag.descend (hs o ho)
    obtain ⟨hp,ht⟩ := ih hn
    rw [locate,Nat.succ_mul h]
    exact ⟨hp,show a.cost + 3*f.scan + (f.locate t P Z h C').cost ≤ f.scan+(h*(f.budget+3*f.scan)+(f.budget+3*f.scan)) by
      change a.cost ≤ _ at ha
      omega⟩

theorem loop_ok (hp : f.optimal t P) :
    f.optimal 0 (f.loop t P).val ∧
    (f.loop t P).cost ≤ f.scan + t*f.roundPrice := by
  induction t generalizing P with
  | zero => rw [loop]; exact ⟨hp,by simp⟩
  | succ t ih =>
    obtain ⟨hz,hc⟩ := classify_ok hf hp
    obtain ⟨hl,ha⟩ := locate_ok hf hz
    obtain ⟨hsol,hb⟩ := ih hl
    rw [loop,Nat.succ_mul t]
    refine ⟨hsol,?_⟩
    dsimp only
    unfold roundPrice at *
    omega

theorem init : f.optimal f.w f.zeroes := by
  intro o ho
  rw [zeroes,get_build ho]
  exact Diag.seed f.bp (fun _ _ => hf.xl _) (fun _ _ => hf.yl _)

end
end MinPlus.Frame
