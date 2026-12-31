import DD.Weave.Book
import DD.Late.Exchange
import DD.Early.Partition
import DD.Early.Covariance

namespace DD.Weave
open KSum Finset Clock Twig Price Budget Early
noncomputable section
variable {V ι : Type} [DecidableEq V] (A : World V ι) (R : ℝ)

def Lights (c : Site V) (f : Funds) :=
  A.slice c.tree*f.high + (1-A.slice c.tree)*f.low ≤
    Budget.early (c.opening A) + Budget.early (c.pressure A) +
      surplus A c.i c.a + surplus A c.j c.b - base A c
def Dark (c : Site V) (f : Funds) :=
  A.slice c.tree*f.high + (1-A.slice c.tree)*f.low ≤ rebate A R c + levy A c

def Funds.add (f g : Funds) : Funds := ⟨f.high+g.high,f.low+g.low⟩
def uniform (p : ℝ) : Funds := ⟨p,p⟩

def afterhours (c : Site V) : Funds :=
  if Late.cherry c.i then
    if Late.cherry c.j then
      ⟨29/1000*Late.joint c.i c.a c.j c.b,50/1000*Late.joint c.i c.a c.j c.b⟩
    else ⟨54/100*e*Late.across c.i c.a c.j c.b,2*e*Late.across c.i c.a c.j c.b⟩
  else if Late.cherry c.j then
    ⟨54/100*e*Late.across c.j c.b c.i c.a,2*e*Late.across c.j c.b c.i c.a⟩
  else uniform 0

def sideMoney (c : Site V) :=
   Budget.early (c.pressure A) + surplus A c.i c.a + surplus A c.j c.b

def plainMoney (c : Site V) := uniform (sideMoney A c +
    (Budget.early (c.opening A) - base A c))

def nearby (c : Site V) := (uniform (sideMoney A c + c.fourExtra A*c.len4)).add
    ⟨9/100*(c.lenL+c.lenR),0⟩

variable {A R} {c : Site V} {f g : Funds}

theorem unite (h : Lights A c f) (k : Dark A R c g) :
    Priced A R c (f.add g) := by
  unfold Lights at h;unfold Dark at k
  unfold Priced earned;dsimp only [Funds.add]
  linarith only [h,k]

theorem children0 (h : c.OK A) : 0 ≤ surplus A c.i c.a ∧ 0 ≤ surplus A c.j c.b :=
  ⟨dropRet h.part.left h.part.legal.2.1,dropRet h.part.right h.part.legal.2.2.2⟩

theorem reserve0 (h : c.OK A) : 0 ≤ levy A c := by
  have x : 0 ≤ c.u := le_max_left ..
  have y : 0 ≤ c.v' := le_max_left ..
  exact add_nonneg (mul_nonneg (by norm_num)
    (add_nonneg (mul_nonneg (Δ_pos _) x) (mul_nonneg (Δ_pos _) y)))
    (div_nonneg (mul_nonneg (Δ_pos _) h.x0) (by norm_num))

theorem available0 (h : c.OK A) (R : ℝ) : 0 ≤ rebate A R c := by
  have r := (Late.quota_bounds h.part.positive c.i c.j).1
  exact ((Late.saving h.part R).available r).1

theorem base_reward (h : c.OK A) : base A c ≤ Budget.early (c.opening A) := h.first_credit

theorem raw0 (h : c.OK A) : Lights A c (uniform 0) := by
  have q := children0 h
  simp only [Lights,uniform,mul_zero,add_zero]
  linarith [base_reward h,h.pressure_integral,q.1,q.2]

theorem full_money (A : World V ι) (c : Site V) : Lights A c (plainMoney A c) := by
  simp only [Lights,plainMoney,uniform,sideMoney];exact le_of_eq (by ring)

theorem support_cost (h : c.OK A) {v} (mem : v ∈ labels c.tree) :
    9/100*A.slice c.tree ≤ c.threeExtra A v := by
  have a := h.part.sub c.both_full.1
  have b := h.part.sub c.both_full.2
  have u := h.part.sub mem
  have m := A.rates.toCover
  have z : 0 ≤ c.noise A v :=
    add_nonneg (add_nonneg (pair_bounds m a b).1 (pair_bounds m a u).1) (pair_bounds m b u).1
  exact le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (θ_bounds _).2)) z)

theorem near_money (h : c.OK A) : Lights A c (nearby A c) := by
  have q := h.pay_open
  have l := mul_le_mul_of_nonneg_right (support_cost h (Site.OK.on_left c))
    (show 0 ≤ c.lenL from le_max_left ..)
  have r := mul_le_mul_of_nonneg_right (support_cost h (Site.OK.on_right c))
    (show 0 ≤ c.lenR from le_max_left ..)
  change base A c + _ + _ + _ ≤ _ at q
  simp only [Lights,nearby,Funds.add,uniform,sideMoney]
  linarith only [q,l,r]
end
end DD.Weave
