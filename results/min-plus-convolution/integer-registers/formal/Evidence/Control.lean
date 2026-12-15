import Evidence.ControlOutput

/-!
One outer program for any implementation of the required products.
The cost proof follows its executions. In particular the bit strings,
record fields, chosen half-intervals, replies and output scans are the
same objects that determine the returned rows. There is no input
containing the answers, the product requests or a running-time bound.
-/
namespace MinPlus.Control
open Frame
noncomputable section

def run (e : Engine) (a b : List Wire.Word) : Run (List Wire.Row) :=
  let t := front a b
  let f := t.val.f
  let i := zeros f
  let r := loop e f f.w i.val
  let z := flags f 0 0
  let c := batch e f 0 f.d r.val z.val i.val
  let out := flush f t.val.T t.val.slots r.val c.val
  ⟨out.val, t.cost+i.cost+r.cost+z.cost+c.cost+out.cost+unit f⟩

def interim (p : Nat → Nat → Nat) (f : Frame) :=
  f.w*perRound p f + price p f + (4*f.w+30)*sweep f

/-- p receives the common volume and the ordinary input-width parameter
of one call. Only monotonicity in the latter is needed. -/
def limit (p : Nat → Nat → Nat) (L z : Nat) :=
  let n := Wire.volume L
  let u := (z+2)*3
  let a := n*fee z
  let c := p n u + 40*a
  inCost L z + (z*(4*c+34*a+z*(c+7*a)) + c + (4*z+30)*a)

def Mono (p : Nat → Nat → Nat) := ∀ n i j, i ≤ j → p n i ≤ p n j

theorem interim_le {p : Nat → Nat → Nat} (hp : Mono p)
    (a b : List Wire.Word) :
    let L := a.length+b.length
    let z := Wire.B a b
    let f := (input a b).f
    inCost L z + interim p f ≤ limit p L z := by
  intro L z f
  have hd : f.d ≤ z := (Wire.widths a b).1
  have hw : f.w ≤ z := (Wire.widths a b).2.1
  have hn : f.n = Wire.volume L := (Wire.widths a b).2.2
  have hu : f.u ≤ (z+2)*3 := by unfold Frame.u; omega
  let a' := f.n * fee z
  let c := p f.n ((z+2)*3) + 40*a'
  have ha : sweep f ≤ a' := Nat.mul_le_mul_left _ (unit_bound hw)
  have hc : price p f ≤ c := Nat.add_le_add (hp _ _ _ hu) (Nat.mul_le_mul_left _ ha)
  have hr : perRound p f ≤ 4*c+34*a'+z*(c+7*a') := by
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hc)
      (Nat.mul_le_mul_left _ ha)) (Nat.mul_le_mul hd (Nat.add_le_add hc (Nat.mul_le_mul_left _ ha)))
  unfold limit; rw [← hn]
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul hw hr) hc)
    (Nat.mul_le_mul (by omega) ha)) _

theorem run_bound {e : Engine} {p : Nat → Nat → Nat} (hE : Contract e p)
    (a b : List Wire.Word) :
    (run e a b).val = (Wire.machine a b).val ∧
    (run e a b).cost ≤ inCost (a.length+b.length) (Wire.B a b) + interim p (input a b).f := by
  let f := (input a b).f
  have hf : f.Good := good _ _
  have hT : (input a b).T < f.R := by
    have hm : Signed.m (a.map Wire.read) (b.map Wire.read) ≤ f.w := by
      unfold f input frame; dsimp only; omega
    have h : (input a b).T ≤ f.H := Nat.pow_le_pow_right (by decide) hm
    have := hf.room
    unfold Frame.R; omega
  have hm : (input a b).slots ≤ f.N := by
    have ht : size (a.map Wire.read) (b.map Wire.read) < f.N := (sizes _).1
    unfold size at ht
    change Signed.slots _ _ ≤ _
    unfold Signed.slots; split <;> omega
  let P := (f.loop f.w f.zeroes).val
  let C := (f.batch 0 f.d P (f.fill 0 0) f.zeroes).val
  have ho : f.optimal 0 P := (Frame.loop_ok hf (Frame.init hf)).1
  have hs := Frame.allsafe hf ho (by decide : 0 < 2) (by decide : 0 < 2)
  have ready : Ready f P C :=
    fun i hi => ⟨(ho i hi).1, bounded_reply hf hs 0 f.d hi⟩
  have hc := front_cost a b
  have hz := zeros_cost f
  obtain ⟨lp,lc⟩ := loop_run hE hf (Frame.init hf) (Nat.le_refl _)
  have fv : (flags f 0 0).val = f.fill 0 0 := tab_val _ _
  have fc : (flags f 0 0).cost ≤ 3*sweep f := by
    apply tab_cost; intro _ _
    apply charge; have := lane_big f
    have : (Scalar.lit 0).len = 2 := rfl
    omega
  obtain ⟨bv,bc⟩ := batch_run hE hf hs (Nat.zero_le _) (Nat.le_refl _)
  have oc := flush_cost hf ready hT hm
  simp only [run,front_val]
  change (flush _ _ _ _ _).val = _ ∧ _
  rw [zeros_val,lp,fv,bv,flush_val]
  constructor
  · simp only [Wire.machine,Wire.cached_eq]; rfl
  · refine (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add hc hz) lc) fc) bc) oc) (Nat.le_refl (unit f))).trans ?_
    change _ ≤ _ + interim p f
    unfold interim
    nlinarith only [unit_le f]

theorem verified {e : Engine} {p : Nat → Nat → Nat}
    (hE : Contract e p) (hp : Mono p) (a b : List Wire.Word) :
    (run e a b).val = (Wire.machine a b).val ∧
    Signed.Solved (a.map Wire.read) (b.map Wire.read) ((run e a b).val.map Wire.unpack) ∧
    (run e a b).cost ≤ limit p (a.length+b.length) (Wire.B a b) := by
  obtain ⟨hv,hc⟩ := run_bound hE a b
  exact ⟨hv,by rw [hv]; exact (Wire.verified _ _).1, hc.trans (interim_le hp a b)⟩

end
end MinPlus.Control
