import Word3.StreamConvert

/-! Copy in either direction between compact and padded coordinates. -/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I m n : Store} {s w l a R d u v src dst p q : ℕ}
    {e : Fin a ↪ Fin R} {dir : Direction}

def Visible (i : ℕ) := (i < 4 ∨ 16 ≤ i) ∧ i < 29

def Buffer (s p n : ℕ) := 29 ≤ p ∧ p+n ≤ s

theorem Buffer.seg {t : ℕ} (h : Buffer s p t) : Segment s p t := ⟨by have := h.1; omega, h.2⟩

theorem Buffer.visible {t : ℕ} (h : Buffer s p t) : 29 ≤ s := by unfold Buffer at h; omega

def fromSize (dir : Direction) (a R d : ℕ) := match dir with
  | .pad => a^d
  | .read => R^d

def toSize (dir : Direction) (a R d : ℕ) := match dir with
  | .pad => R^d
  | .read => a^d

def fromIx (dir : Direction) (e : Fin a ↪ Fin R) (x : Index a d) := match dir with
  | .pad => offset x
  | .read => offset (spread e d x)

def toIx (dir : Direction) (e : Fin a ↪ Fin R) (x : Index a d) := match dir with
  | .pad => offset (spread e d x)
  | .read => offset x

theorem fromIx_lt (dir : Direction) (e : Fin a ↪ Fin R) (x : Index a d) :
    fromIx dir e x < fromSize dir a R d := by cases dir <;> exact offset_lt _

theorem toIx_lt (dir : Direction) (e : Fin a ↪ Fin R) (x : Index a d) :
    toIx dir e x < toSize dir a R d := by cases dir <;> exact offset_lt _

theorem toIx_injective {x y : Index a d} (h : toIx dir e x = toIx dir e y) : x = y := by
  cases dir with
  | pad => exact (spread e d).injective (offset_injective h)
  | read => exact offset_injective h

theorem deposit_run (hs : 29 ≤ s) (hsw : s ≤ w) (hsrc : Visible src) (hdst : Visible dst)
    (ha : p+u < s) (hb : q+v < s) (hlo : 29 ≤ p) (hlo' : 29 ≤ q)
    (hp : m src = (p : ℤ)) (hq : m dst = (q : ℤ))
    (hu : m (fromReg dir) = (u : ℤ)) (hv : m (toReg dir) = (v : ℤ))
    (hw : (m (p+u)).natAbs ≤ w) :
    ∃ n, Run I l s w (deposit dir src dst) m n 69 ∧ n (q+v) = m (p+u) ∧
      (∀ i, i < 14 ∨ 16 ≤ i → i ≠ q+v → n i = m i) := by
  obtain ⟨hsrc₁,hsrc₂⟩ := hsrc
  obtain ⟨hdst₁,hdst₂⟩ := hdst
  have hf : fromReg dir < 14 := by cases dir <;> decide
  have ht : toReg dir < 14 := by cases dir <;> decide
  let m₁ := Ram.set m 14 (↑(p+u : ℕ))
  let m₂ := Ram.set m₁ 15 (m (p+u))
  let m₃ := Ram.set m₂ 14 (↑(q+v : ℕ))
  let m₄ := Ram.set m₃ (q+v) (m (p+u))
  have h₁ : Run I l s w (.atom (.bin 14 .add src (fromReg dir))) m m₁ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,hp,hu,Int.natCast_add]) (by rw [Int.natAbs_natCast]; omega)
  have h₂ : Run I l s w (.atom (.load 15 14)) m₁ m₂ 16 :=
    run_load (by omega) (by omega) ha (set_same _ _ _) (set_ne _ _ (by omega)) hw
  have hg : Fixed 14 16 m m₂ :=
    (Fixed.update _ _ (by decide : 14 ≤ 14) (by decide : 14 < 16)).trans
      (Fixed.update _ _ (by decide : 14 ≤ 15) (by decide : 15 < 16))
  have h₃ : Run I l s w (.atom (.bin 14 .add dst (toReg dir))) m₂ m₃ 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,hg dst (by omega),hg.low ht,hq,hv,Int.natCast_add])
      (by rw [Int.natAbs_natCast]; omega)
  have h₄ : Run I l s w (.atom (.store 14 15)) m₃ m₄ 16 :=
    run_store (by omega) (by omega) hb (set_same _ _ _)
      ((set_ne _ _ (by decide : 15 ≠ 14)).trans (set_same _ _ _)) hw
  exact ⟨m₄, .seq h₁ (.seq h₂ (.seq h₃ (.seq h₄ .skip))), set_same _ _ _,
    fun i hi he => (set_ne _ _ he).trans ((set_ne _ _ (by omega : i ≠ 14)).trans (hg _ hi))⟩

structure Move (dir : Direction) (e : Fin a ↪ Fin R) (d s w src dst p q : ℕ) : Prop where
  rank : 1 < R
  radix : R ≤ w
  pow : R^d ≤ w
  words : s ≤ w
  fromSlot : Visible src
  toSlot : Visible dst
  fromBuf : Buffer s p (fromSize dir a R d)
  toBuf : Buffer s q (toSize dir a R d)
  apart : ∀ i < fromSize dir a R d, Outside (p+i) q (toSize dir a R d)

structure Readable (dir : Direction) (e : Fin a ↪ Fin R) (d w src dst p q : ℕ) (m : Store) : Prop where
  fromSlot : m src = (p : ℤ)
  toSlot : m dst = (q : ℤ)
  depth : m 0 = (d : ℤ)
  one : m 28 = 1
  data : ∀ x : Index a d, (m (p+fromIx dir e x)).natAbs ≤ w

theorem item_run (h : Move dir e d s w src dst p q)
    (hm : Readable dir e d w src dst p q m) (x : Index a d)
    (hc : m 4 = (↑(offset x+1 : ℕ))) :
    ∃ n, Run I l s w (item dir e src dst) m n (194+d*digitCost a) ∧
      n 4 = (offset x : ℤ) ∧ n (q+toIx dir e x) = m (p+fromIx dir e x) ∧
      (∀ i, i < 4 ∨ 16 ≤ i → i ≠ q+toIx dir e x → n i = m i) := by
  have hs := h.fromBuf.visible
  have hix := (offset_lt x).le.trans ((Nat.pow_le_pow_left (radix_le e) _).trans h.pow)
  let z := Ram.set m 4 (offset x : ℤ)
  have hstart : Run I l s w (.atom (.bin 4 .sub 4 28)) m z 16 :=
    run_bin _ (by omega) (by omega) (by omega)
      (by rw [Op.eval,hc,hm.one]; omega) (by rwa [Int.natAbs_natCast])
  have hf : Fixed 4 16 m z := Fixed.update _ _ (by decide) (by decide)
  obtain ⟨y, htranslate, hy, hg⟩ := translate_run (I := I) (l := l)
    hs h.rank h.radix h.pow e x ((hf.low (by decide : 0 < 4)).trans hm.depth)
    (set_same _ _ _) ((hf.high (by decide : 16 ≤ 28)).trans hm.one)
  have he := hf.trans (hg.weaken (by decide : 4 ≤ 5) le_rfl)
  have hy₄ : y 4 = (offset x : ℤ) := (hg.low (by decide : 4 < 5)).trans (set_same _ _ _)
  have hfrom : y (fromReg dir) = (fromIx dir e x : ℤ) := by
    cases dir with
    | pad => exact hy₄
    | read => exact hy
  have hto : y (toReg dir) = (toIx dir e x : ℤ) := by
    cases dir with
    | pad => exact hy
    | read => exact hy₄
  have hv := he.high (h.fromBuf.seg.upper (fromIx dir e x))
  obtain ⟨n, hdep, hout, hh⟩ := deposit_run (I := I) (l := l)
    hs h.words h.fromSlot h.toSlot (h.fromBuf.seg.index (fromIx_lt dir e x))
    (h.toBuf.seg.index (toIx_lt dir e x)) h.fromBuf.1 h.toBuf.1
    ((he _ h.fromSlot.1).trans hm.fromSlot) ((he _ h.toSlot.1).trans hm.toSlot)
    hfrom hto (by rw [hv]; exact hm.data _)
  have hlo := h.toBuf.1
  have hr := Run.seq hstart (Run.seq htranslate hdep)
  rw [show 194+d*digitCost a = 16+(translateCost a d+69+1)+1 by unfold translateCost; omega]
  exact ⟨n, hr, (hh _ (by decide) (by omega)).trans hy₄, hout.trans hv,
    fun i hi hne => (hh _ (by omega) hne).trans (he _ hi)⟩

end Word3.Stream
