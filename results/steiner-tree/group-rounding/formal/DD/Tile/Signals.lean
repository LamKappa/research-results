import DD.Tile.Cards
import DD.Tile.Core
/-! The first eleven coordinates contain just the physical fork data and
their four clamps. Relations are closed, so a boundary choice is covered
in every incident part. -/
namespace DD.Tile
namespace Signal
open Term Page
def x := atom 0
def y := atom 1
def z := atom 2
def u := atom 3
def v := atom 4
def q := atom 5
def extra := atom 6
def k := atom 7
def d := atom 8
def V := atom 9
def o := atom 10

def g := y-x
def t := x+z
def r := x-z
def v₀ := v-extra
def w := (1/2:ℚ) • (x-u)
def W := (1/2:ℚ) • (y-v)
def G := x-w
def H := y-W
def A := k-d
def press := cE2 • V + cE3 • (A-V)

def baseRows : Page :=
  facts [z,x-z,y-x,u,x-u,v,y-v,y,g-extra,v-extra,k-u,x-k,u+v-k,k-v₀,
    u+v₀-k,d,k-d,z-d,V,A-V,V-u+z,V-v₀+z,o,u-o,v-o,d-o,u+v-d-o] ++
  higher extra 0 (v-x) ++
  either [one (u-k),one (v-k),(G-k,H-k)] ++
  either [one (k-x),one (k-u-v),one (k-G),one (k-H)] ++
  either (two (d-k) (d-z)) ++
  either [one (-V),one (u-z-V),one (v₀-z-V)] ++
  either [one (o-u),one (o-v),one (o-d),one (o-u-v+d)]

def before (a : Role) : Term :=
  (23/18-cB:ℚ) • z + cL • g + ct • (z-d) + cL • extra -
  (if a.unary then 0 else cE • (k-u-v₀+o) + (40/1000:ℚ) • g) +
  (a.j.level+a.ty.level-a.i.upper) • g + a.i.level • u + a.j.level • v -
  a.ty.level • z + a.factor • press

structure Read (s : ℕ → ℝ) (b : Geo) : Prop where
  xE : eval s x = b.x
  yE : eval s y = b.y
  zE : eval s z = b.z
  uE : eval s u = b.u
  vE : eval s v = b.v
  qE : eval s q = b.q
  exE : eval s extra = b.excess
  kE : eval s k = b.k
  dE : eval s d = b.d
  VE : eval s V = b.vStar
  oE : eval s o = b.o

namespace Read
variable {s : ℕ → ℝ} {b : Geo} (e : Read s b)
include e

theorem eg : eval s g = b.g := by rw [g,ev_sub,e.yE,e.xE];rfl
theorem et : eval s t = b.t := by rw [t,ev_add,e.xE,e.zE];rfl
theorem er : eval s r = b.r := by rw [r,ev_sub,e.xE,e.zE];rfl
theorem ew : eval s w = b.w := by rw [w,ev_scale,ev_sub,e.xE,e.uE,Geo.w];push_cast;ring
theorem eW : eval s W = b.W := by rw [W,ev_scale,ev_sub,e.yE,e.vE,Geo.W];push_cast;ring
theorem eG : eval s G = b.G := by rw [G,ev_sub,e.xE,e.ew];rfl
theorem eH : eval s H = b.H := by rw [H,ev_sub,e.yE,e.eW];rfl
theorem ev0 : eval s v₀ = b.v-b.excess := by rw [v₀,ev_sub,e.vE,e.exE]

theorem eA : eval s A = b.uStar := by
  rw [A,ev_sub,e.kE,e.dE,←(Geo.Legal.credit b).1]
theorem ePress : eval s press = b.pressure := by
  have e2 : (cE2:ℝ) = Price.E₂ := change_units.2.2.2.2.2.2.1
  have e3 : (cE3:ℝ) = Price.E₃ := change_units.2.2.2.2.2.2.2.1
  rw [press,ev_add,ev_scale,ev_scale,ev_sub,eA e,e.VE,e2,e3];rfl

set_option maxHeartbeats 900000 in
theorem base (h : b.Legal) : baseRows.Live s := by
  have vu : b.v-b.excess ≤ b.k := by rw [Geo.Legal.v_cut];exact h.vk
  have lim : b.excess ≤ b.g := max_le h.g0 (by unfold Geo.g;linarith [h.vy])
  have vv : b.excess ≤ b.v := max_le h.v0 (sub_le_self _ h.x0)
  have eu : 0 ≤ b.vStar := le_max_left ..
  have ev : b.vStar ≤ b.uStar :=
    max_le_max le_rfl (by linarith [min_le_left b.k (max b.u b.v)])
  have va : b.u-b.z ≤ b.vStar := by
    rw [h.maxV];exact (le_max_left ..).trans (le_max_right ..)
  have vb : b.v-b.excess-b.z ≤ b.vStar := by
    rw [h.maxV];exact (le_max_right ..).trans (le_max_right ..)
  have co := Geo.Legal.o_id b
  have ou := (co.trans_le (min_le_left ..)).trans (min_le_left ..)
  have ov := (co.trans_le (min_le_left ..)).trans (min_le_right ..)
  have od := (co.trans_le (min_le_right ..)).trans (min_le_left ..)
  have os := (co.trans_le (min_le_right ..)).trans (min_le_right ..)
  simp only [baseRows,join_live,higher_live,two_simple,three_live,four_live]
  simp only [one,facts_live,List.forall_mem_cons,List.not_mem_nil,false_implies,ev_add,ev_neg,ev_sub,ev_zero,
    e.eg,e.eA,e.eG,e.eH,e.ev0,e.xE,e.yE,e.zE,e.uE,e.vE,e.exE,e.kE,e.dE,e.VE,e.oE]
  refine ⟨⟨⟨⟨⟨⟨?_,rfl⟩,?_⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · have U := h.uk
    have K := Geo.Legal.kx b
    have Y := Geo.Legal.kuv b
    have cut := h.k_cut
    have small := Geo.Legal.dk b
    have dz := Geo.Legal.dz b
    have ononneg := h.o0
    have d0 := h.d0
    have y0 := h.y0
    obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ := h
    repeat' first | apply And.intro | exact fun _ => True.intro | linarith only [a1,a2,a3,a4,a5,a6,a7,vu,lim,vv,eu,ev,va,
      vb,ou,ov,od,os,U,K,Y,cut,small,dz,ononneg,d0,y0,(Geo.Legal.credit b).1]
  · have q0 : b.k ≤ max (max b.u b.v) (min b.G b.H) :=
      (min_le_right ..).trans (min_le_right ..)
    rcases le_max_iff.mp q0 with u|g
    · rcases le_max_iff.mp u with left|right
      · exact Or.inl ⟨sub_nonneg.mpr left,le_rfl⟩
      · exact Or.inr (Or.inl ⟨sub_nonneg.mpr right,le_rfl⟩)
    · exact Or.inr (Or.inr ⟨sub_nonneg.mpr (g.trans (min_le_left ..)),
        sub_nonneg.mpr (g.trans (min_le_right ..))⟩)
  · have q0 : min b.x (min (b.u+b.v) (max (max b.u b.v) (min b.G b.H))) ≤ b.k := le_rfl
    rcases min_le_iff.mp q0 with u|g
    · exact Or.inl (by linarith)
    rcases min_le_iff.mp g with v|w
    · exact Or.inr (Or.inl (by linarith))
    have pair := (le_max_right ..).trans w
    exact Or.inr (Or.inr ((min_le_iff.mp pair).imp sub_nonneg.mpr sub_nonneg.mpr))
  · exact (min_choice b.k b.z).imp (fun f => sub_nonneg.mpr f.ge) (fun f => sub_nonneg.mpr f.ge)
  · have hV := h.maxV
    rcases max_choice 0 (max (b.u-b.z) (b.v-b.excess-b.z)) with p|p
    · exact Or.inl ⟨by linarith,le_rfl⟩
    · rcases max_choice (b.u-b.z) (b.v-b.excess-b.z) with q|q
      · exact Or.inr (Or.inl ⟨by linarith,le_rfl⟩)
      · exact Or.inr (Or.inr ⟨by linarith,le_rfl⟩)
  · have h0 := min_le_iff.mp co.ge
    rcases h0 with l|l
    · exact ((min_le_iff.mp l).imp sub_nonneg.mpr sub_nonneg.mpr).imp_right Or.inl
    · rcases min_le_iff.mp l with u|u
      · exact Or.inr (Or.inr (Or.inl (by linarith)))
      · exact Or.inr (Or.inr (Or.inr (by linarith)))
end Read
end Signal
end DD.Tile
