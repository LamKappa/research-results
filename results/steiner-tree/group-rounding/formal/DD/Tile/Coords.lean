import DD.Tile.Bus
/-! Scalar simplification lemmas for the assigned auxiliary coordinates. -/
namespace DD.Tile.Signal.State
open Term
noncomputable section
variable {a : Job} {b : Geo} {direct : Bool} {s : ℕ → ℝ} (h : State a b direct s)
include h

theorem v11 : eval s (atom 11) = min b.z b.v :=
  h.along 11 (by decide)

theorem v12 : eval s (atom 12) = min b.z b.u :=
  h.along 12 (by decide)

theorem v13 : eval s (atom 13) = max 0 (b.u-b.z) :=
  h.along 13 (by decide)

theorem v14 : eval s (atom 14) = max 0 (b.v-b.z) :=
  h.along 14 (by decide)

theorem v15 : eval s (atom 15) = max 0 (min b.x b.v-b.z) :=
  h.along 15 (by decide)

theorem v16 : eval s (atom 16) = max 0 (a.low b-b.uStar) :=
  h.along 16 (by decide)

theorem v17 : eval s (atom 17) = max 0 (b.vStar-a.high b) :=
  h.along 17 (by decide)

theorem v18 : eval s (atom 18) = min (a.low b) (max 0 (b.u-b.z)) :=
  h.along 18 (by decide)

theorem v19 : eval s (atom 19) = min (a.low b) (max 0 (min b.x b.v-b.z)) :=
  h.along 19 (by decide)

theorem v20 : eval s (atom 20) = max 0 (min (a.low b) (max 0 (b.u-b.z))-max 0 (b.v-b.z)) :=
  h.along 20 (by decide)

theorem v21 : eval s (atom 21) = max 0 (min (a.low b) (max 0 (min b.x b.v-b.z))-max 0 (b.u-b.z)) :=
  h.along 21 (by decide)

theorem v22 : eval s (atom 22) = min (b.r/2) b.uStar :=
  h.along 22 (by decide)

theorem m23 (u : a.unary) : eval s (atom 23) = max 0 (b.x-b.W) :=
  by
    rw [h.along 23 (by decide)]
    change (if a.unary then monoSet a b direct 23 else twinSet a b 23) = _
    rw [ite_eq_left u];rfl

theorem m24 (u : a.unary) : eval s (atom 24) = Job.halt b :=
  by
    rw [h.along 24 (by decide)]
    change (if a.unary then monoSet a b direct 24 else twinSet a b 24) = _
    rw [ite_eq_left u];rfl

theorem m25 (u : a.unary) : eval s (atom 25) = min (13/20*b.r) (a.cashed b) :=
  by
    rw [h.along 25 (by decide)]
    change (if a.unary then monoSet a b direct 25 else twinSet a b 25) = _
    rw [ite_eq_left u];rfl

theorem m26 (u : a.unary) : eval s (atom 26) = max 0 (b.g-2*b.z+b.q) :=
  by
    rw [h.along 26 (by decide)]
    change (if a.unary then monoSet a b direct 26 else twinSet a b 26) = _
    rw [ite_eq_left u];rfl

theorem m27 (u : a.unary) : eval s (atom 27) = min b.x (max 0 (b.g-2*b.z+b.q)) :=
  by
    rw [h.along 27 (by decide)]
    change (if a.unary then monoSet a b direct 27 else twinSet a b 27) = _
    rw [ite_eq_left u];rfl

theorem m28 (u : a.unary) : eval s (atom 28) = max 0 (a.power b) :=
  by
    rw [h.along 28 (by decide)]
    change (if a.unary then monoSet a b direct 28 else twinSet a b 28) = _
    rw [ite_eq_left u];rfl

theorem m29 (u : a.unary) : eval s (atom 29) = |b.x-2*b.z| :=
  by
    rw [h.along 29 (by decide)]
    change (if a.unary then monoSet a b direct 29 else twinSet a b 29) = _
    rw [ite_eq_left u];rfl

theorem m30 (u : a.unary) : eval s (atom 30) = |b.g-b.z| :=
  by
    rw [h.along 30 (by decide)]
    change (if a.unary then monoSet a b direct 30 else twinSet a b 30) = _
    rw [ite_eq_left u];rfl

theorem m31 (u : a.unary) : eval s (atom 31) = |b.v-b.z| :=
  by
    rw [h.along 31 (by decide)]
    change (if a.unary then monoSet a b direct 31 else twinSet a b 31) = _
    rw [ite_eq_left u];rfl

theorem m32 (u : a.unary) : eval s (atom 32) = |b.q-b.z| :=
  by
    rw [h.along 32 (by decide)]
    change (if a.unary then monoSet a b direct 32 else twinSet a b 32) = _
    rw [ite_eq_left u];rfl

theorem m33 (u : a.unary) : eval s (atom 33) = min b.x b.H :=
  by
    rw [h.along 33 (by decide)]
    change (if a.unary then monoSet a b direct 33 else twinSet a b 33) = _
    rw [ite_eq_left u];rfl

theorem m34 (u : a.unary) : eval s (atom 34) = max (a.earlyEnd b) (min b.x b.H) :=
  by
    rw [h.along 34 (by decide)]
    change (if a.unary then monoSet a b direct 34 else twinSet a b 34) = _
    rw [ite_eq_left u];rfl

theorem m35 (u : a.unary) : eval s (atom 35) = max 0 (max (a.earlyEnd b) (min b.x b.H)-b.z) :=
  by
    rw [h.along 35 (by decide)]
    change (if a.unary then monoSet a b direct 35 else twinSet a b 35) = _
    rw [ite_eq_left u];rfl

theorem m36 (u : a.unary) : eval s (atom 36) = Job.keep b (a.earlyEnd b) :=
  by
    rw [h.along 36 (by decide)]
    change (if a.unary then monoSet a b direct 36 else twinSet a b 36) = _
    rw [ite_eq_left u];rfl

theorem m37 (u : a.unary) : eval s (atom 37) = max (a.lateEnd b) (min b.x b.H) :=
  by
    rw [h.along 37 (by decide)]
    change (if a.unary then monoSet a b direct 37 else twinSet a b 37) = _
    rw [ite_eq_left u];rfl

theorem m38 (u : a.unary) : eval s (atom 38) = max 0 (max (a.lateEnd b) (min b.x b.H)-b.z) :=
  by
    rw [h.along 38 (by decide)]
    change (if a.unary then monoSet a b direct 38 else twinSet a b 38) = _
    rw [ite_eq_left u];rfl

theorem m39 (u : a.unary) : eval s (atom 39) = Job.keep b (a.lateEnd b) :=
  by
    rw [h.along 39 (by decide)]
    change (if a.unary then monoSet a b direct 39 else twinSet a b 39) = _
    rw [ite_eq_left u];rfl

theorem m40 (u : a.unary) : eval s (atom 40) = max 0 (a.earlyEnd b-b.z) :=
  by
    rw [h.along 40 (by decide)]
    change (if a.unary then monoSet a b direct 40 else twinSet a b 40) = _
    rw [ite_eq_left u];rfl

theorem m41 (u : a.unary) : eval s (atom 41) = max 0 (a.lateEnd b-b.z) :=
  by
    rw [h.along 41 (by decide)]
    change (if a.unary then monoSet a b direct 41 else twinSet a b 41) = _
    rw [ite_eq_left u];rfl

theorem m42 (u : a.unary) : eval s (atom 42) = min (Job.returnDue b (a.earlyEnd b)) (Job.returnDue b (a.lateEnd b)) :=
  by
    rw [h.along 42 (by decide)]
    change (if a.unary then monoSet a b direct 42 else twinSet a b 42) = _
    rw [ite_eq_left u];rfl

theorem m43 (u : a.unary) : eval s (atom 43) = a.thirdFee b direct :=
  by
    rw [h.along 43 (by decide)]
    change (if a.unary then monoSet a b direct 43 else twinSet a b 43) = _
    rw [ite_eq_left u];rfl

theorem m44 (u : a.unary) : eval s (atom 44) = max 0 (Job.keep b (a.earlyEnd b)-b.W) :=
  by
    rw [h.along 44 (by decide)]
    change (if a.unary then monoSet a b direct 44 else twinSet a b 44) = _
    rw [ite_eq_left u];rfl

theorem d23 (u : ¬a.unary) : eval s (atom 23) = min b.g (b.u/2) :=
  by
    rw [h.along 23 (by decide)]
    change (if a.unary then monoSet a b direct 23 else twinSet a b 23) = _
    rw [ite_eq_right u];rfl

theorem d24 (u : ¬a.unary) : eval s (atom 24) = max 0 (b.u/2-b.g) :=
  by
    rw [h.along 24 (by decide)]
    change (if a.unary then monoSet a b direct 24 else twinSet a b 24) = _
    rw [ite_eq_right u];rfl

theorem d25 (u : ¬a.unary) : eval s (atom 25) = max 0 (a.lowCharge b) :=
  by
    rw [h.along 25 (by decide)]
    change (if a.unary then monoSet a b direct 25 else twinSet a b 25) = _
    rw [ite_eq_right u];rfl

theorem d26 (u : ¬a.unary) : eval s (atom 26) = max (b.v-b.w) (b.u-b.W) :=
  by
    rw [h.along 26 (by decide)]
    change (if a.unary then monoSet a b direct 26 else twinSet a b 26) = _
    rw [ite_eq_right u];rfl

theorem d27 (u : ¬a.unary) : eval s (atom 27) = max 0 (max (b.v-b.w) (b.u-b.W)) :=
  by
    rw [h.along 27 (by decide)]
    change (if a.unary then monoSet a b direct 27 else twinSet a b 27) = _
    rw [ite_eq_right u];rfl

theorem d28 (u : ¬a.unary) : eval s (atom 28) = min b.u b.v :=
  by
    rw [h.along 28 (by decide)]
    change (if a.unary then monoSet a b direct 28 else twinSet a b 28) = _
    rw [ite_eq_right u];rfl

theorem d29 (u : ¬a.unary) : eval s (atom 29) = Job.multiple b :=
  by
    rw [h.along 29 (by decide)]
    change (if a.unary then monoSet a b direct 29 else twinSet a b 29) = _
    rw [ite_eq_right u];rfl

theorem d30 (u : ¬a.unary) : eval s (atom 30) = a.singleExtra b :=
  by
    rw [h.along 30 (by decide)]
    change (if a.unary then monoSet a b direct 30 else twinSet a b 30) = _
    rw [ite_eq_right u];rfl

theorem d31 (u : ¬a.unary) : eval s (atom 31) = min b.o (b.u+b.v-b.k) :=
  by
    rw [h.along 31 (by decide)]
    change (if a.unary then monoSet a b direct 31 else twinSet a b 31) = _
    rw [ite_eq_right u];rfl

theorem d32 (u : ¬a.unary) : eval s (atom 32) = max b.w b.W :=
  by
    rw [h.along 32 (by decide)]
    change (if a.unary then monoSet a b direct 32 else twinSet a b 32) = _
    rw [ite_eq_right u];rfl

theorem d33 (u : ¬a.unary) : eval s (atom 33) = max 0 (b.x-max b.w b.W) :=
  by
    rw [h.along 33 (by decide)]
    change (if a.unary then monoSet a b direct 33 else twinSet a b 33) = _
    rw [ite_eq_right u];rfl

theorem d34 (u : ¬a.unary) : eval s (atom 34) = Job.clip b :=
  by
    rw [h.along 34 (by decide)]
    change (if a.unary then monoSet a b direct 34 else twinSet a b 34) = _
    rw [ite_eq_right u];rfl

theorem d35 (u : ¬a.unary) : eval s (atom 35) = if a.i == Kind.C then max 0 (b.u-b.W) else max 0 (b.v-b.w) :=
  by
    rw [h.along 35 (by decide)]
    change (if a.unary then monoSet a b direct 35 else twinSet a b 35) = _
    rw [ite_eq_right u];rfl

theorem d36 (u : ¬a.unary) : eval s (atom 36) = a.moveC b :=
  by
    rw [h.along 36 (by decide)]
    change (if a.unary then monoSet a b direct 36 else twinSet a b 36) = _
    rw [ite_eq_right u];rfl

theorem d37 (u : ¬a.unary) : eval s (atom 37) = max 0 (b.x - (if a.way == 1 then b.W else b.w)) :=
  by
    rw [h.along 37 (by decide)]
    change (if a.unary then monoSet a b direct 37 else twinSet a b 37) = _
    rw [ite_eq_right u];rfl

theorem d38 (u : ¬a.unary) : eval s (atom 38) = a.crop b :=
  by
    rw [h.along 38 (by decide)]
    change (if a.unary then monoSet a b direct 38 else twinSet a b 38) = _
    rw [ite_eq_right u];rfl

theorem d39 (u : ¬a.unary) : eval s (atom 39) = max (Job.pushed a.left b.w b.G) (Job.pushed a.right b.W b.H) :=
  by
    rw [h.along 39 (by decide)]
    change (if a.unary then monoSet a b direct 39 else twinSet a b 39) = _
    rw [ite_eq_right u];rfl

theorem d40 (u : ¬a.unary) : eval s (atom 40) = max 0 (a.available b - Job.endAt a.left b.G) :=
  by
    rw [h.along 40 (by decide)]
    change (if a.unary then monoSet a b direct 40 else twinSet a b 40) = _
    rw [ite_eq_right u];rfl

theorem d41 (u : ¬a.unary) : eval s (atom 41) = max 0 (a.available b + b.g - Job.endAt a.right b.H) :=
  by
    rw [h.along 41 (by decide)]
    change (if a.unary then monoSet a b direct 41 else twinSet a b 41) = _
    rw [ite_eq_right u];rfl

theorem d42 (u : ¬a.unary) : eval s (atom 42) = min (13/2000*a.area b) (3/5*Price.E*b.o) :=
  by
    rw [h.along 42 (by decide)]
    change (if a.unary then monoSet a b direct 42 else twinSet a b 42) = _
    rw [ite_eq_right u];rfl

theorem d43 (u : ¬a.unary) : eval s (atom 43) = max 0 (b.d-b.v) :=
  by
    rw [h.along 43 (by decide)]
    change (if a.unary then monoSet a b direct 43 else twinSet a b 43) = _
    rw [ite_eq_right u];rfl

theorem d44 (u : ¬a.unary) : eval s (atom 44) = (a.badge false).net b.x b.u (b.d-b.v) :=
  by
    rw [h.along 44 (by decide)]
    change (if a.unary then monoSet a b direct 44 else twinSet a b 44) = _
    rw [ite_eq_right u];rfl

theorem d45 (u : ¬a.unary) : eval s (atom 45) = max 0 (b.d-b.u) :=
  by
    rw [h.along 45 (by decide)]
    change (if a.unary then monoSet a b direct 45 else twinSet a b 45) = _
    rw [ite_eq_right u];rfl

theorem d46 (u : ¬a.unary) : eval s (atom 46) = (a.badge true).net b.y b.v (b.d-b.u) :=
  by
    rw [h.along 46 (by decide)]
    change (if a.unary then monoSet a b direct 46 else twinSet a b 46) = _
    rw [ite_eq_right u];rfl

end
end DD.Tile.Signal.State
