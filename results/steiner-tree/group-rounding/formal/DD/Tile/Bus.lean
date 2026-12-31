import DD.Tile.Value
/-! A realization of the signed fork coordinates. Offsets 48 and above
are allocated by the real interpolation lemma, with no rationality premise. -/
namespace DD.Tile.Signal
open Kind Term
noncomputable section

def monoSet (a : Job) (b : Geo) (direct : Bool) : ℕ → ℝ
  | 23 => max 0 (b.x-b.W)
  | 24 => Job.halt b
  | 25 => min (13/20*b.r) (a.cashed b)
  | 26 => max 0 (b.g-2*b.z+b.q)
  | 27 => min b.x (max 0 (b.g-2*b.z+b.q))
  | 28 => max 0 (a.power b)
  | 29 => |b.x-2*b.z|
  | 30 => |b.g-b.z|
  | 31 => |b.v-b.z|
  | 32 => |b.q-b.z|
  | 33 => min b.x b.H
  | 34 => max (a.earlyEnd b) (min b.x b.H)
  | 35 => max 0 (max (a.earlyEnd b) (min b.x b.H)-b.z)
  | 36 => Job.keep b (a.earlyEnd b)
  | 37 => max (a.lateEnd b) (min b.x b.H)
  | 38 => max 0 (max (a.lateEnd b) (min b.x b.H)-b.z)
  | 39 => Job.keep b (a.lateEnd b)
  | 40 => max 0 (a.earlyEnd b-b.z)
  | 41 => max 0 (a.lateEnd b-b.z)
  | 42 => min (Job.returnDue b (a.earlyEnd b)) (Job.returnDue b (a.lateEnd b))
  | 43 => a.thirdFee b direct
  | 44 => max 0 (Job.keep b (a.earlyEnd b)-b.W)
  | _ => 0

def twinSet (a : Job) (b : Geo) : ℕ → ℝ
  | 23 => min b.g (b.u/2)
  | 24 => max 0 (b.u/2-b.g)
  | 25 => max 0 (a.lowCharge b)
  | 26 => max (b.v-b.w) (b.u-b.W)
  | 27 => max 0 (max (b.v-b.w) (b.u-b.W))
  | 28 => min b.u b.v
  | 29 => Job.multiple b
  | 30 => a.singleExtra b
  | 31 => min b.o (b.u+b.v-b.k)
  | 32 => max b.w b.W
  | 33 => max 0 (b.x-max b.w b.W)
  | 34 => Job.clip b
  | 35 => if a.i == C then max 0 (b.u-b.W) else max 0 (b.v-b.w)
  | 36 => a.moveC b
  | 37 => max 0 (b.x - (if a.way == 1 then b.W else b.w))
  | 38 => a.crop b
  | 39 => max (Job.pushed a.left b.w b.G) (Job.pushed a.right b.W b.H)
  | 40 => max 0 (a.available b - Job.endAt a.left b.G)
  | 41 => max 0 (a.available b + b.g - Job.endAt a.right b.H)
  | 42 => min (13/2000*a.area b) (3/5*Price.E*b.o)
  | 43 => max 0 (b.d-b.v)
  | 44 => (a.badge false).net b.x b.u (b.d-b.v)
  | 45 => max 0 (b.d-b.u)
  | 46 => (a.badge true).net b.y b.v (b.d-b.u)
  | _ => 0

def layout (a : Job) (b : Geo) (direct : Bool) : ℕ → ℝ
  | 0 => b.x
  | 1 => b.y
  | 2 => b.z
  | 3 => b.u
  | 4 => b.v
  | 5 => b.q
  | 6 => b.excess
  | 7 => b.k
  | 8 => b.d
  | 9 => b.vStar
  | 10 => b.o
  | 11 => min b.z b.v
  | 12 => min b.z b.u
  | 13 => max 0 (b.u-b.z)
  | 14 => max 0 (b.v-b.z)
  | 15 => max 0 (min b.x b.v-b.z)
  | 16 => max 0 (a.low b-b.uStar)
  | 17 => max 0 (b.vStar-a.high b)
  | 18 => min (a.low b) (max 0 (b.u-b.z))
  | 19 => min (a.low b) (max 0 (min b.x b.v-b.z))
  | 20 => max 0 (min (a.low b) (max 0 (b.u-b.z))-max 0 (b.v-b.z))
  | 21 => max 0 (min (a.low b) (max 0 (min b.x b.v-b.z))-max 0 (b.u-b.z))
  | 22 => min (b.r/2) b.uStar
  | n => if a.unary then monoSet a b direct n else twinSet a b n

structure State (a : Job) (b : Geo) (direct : Bool) (v : ℕ → ℝ) : Prop
    extends Surface a b v, Read v b where
  along : ∀ i < 48, eval v (atom i) = layout a b direct i

theorem state {a : Job} {b : Geo} (m : Measured a b) (direct : Bool) :
    ∃ v, State a b direct v := by
  obtain ⟨v,h,e⟩ := place m (layout a b direct)
  have w (i) (hi : i < 48) : eval v (atom i) = layout a b direct i := by
    rw [ev_atom,Nat.mod_eq_of_lt (hi.trans (by decide)),e _ hi]
  exact ⟨v,h,⟨w 0 (by decide),w 1 (by decide),w 2 (by decide),w 3 (by decide),
     w 4 (by decide),w 5 (by decide),w 6 (by decide),w 7 (by decide),w 8 (by decide),
     w 9 (by decide),w 10 (by decide)⟩,w⟩
end
end DD.Tile.Signal
