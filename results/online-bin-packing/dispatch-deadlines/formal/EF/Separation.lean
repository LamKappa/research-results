import EF.Prices

/-! Each bin goes to the last offline time no later than its deadline.
Two bins in the same group have disjoint intervals of uncovered cost. -/
noncomputable section
namespace OBP.EF
open Multiset

def Group (T : List ℝ) (t : ℝ) (b : Bin) : Prop :=
  Here b t ∧ ∃ x ∈ b, ∀ v ∈ T, v ≤ x.d → v ≤ t

theorem grouped {b : Bin} {T : List ℝ} (ha : Avail T b) (hn : b ≠ 0) :
    ∃ t ∈ T, Group T t b := by
  classical
  obtain ⟨x,hx⟩ := exists_mem_of_ne_zero hn
  obtain ⟨z,hz,hm⟩ := b.toFinset.exists_min_image Item.d ⟨x,by simpa⟩
  replace hz := Multiset.mem_toFinset.mp hz
  obtain ⟨s,hs,hsa,hsd⟩ := ha z hz
  let F := T.toFinset.filter (fun t => t ≤ z.d)
  have mem (t : ℝ) : t ∈ F ↔ t ∈ T ∧ t ≤ z.d := by simp [F]
  have ms := (mem s).mpr ⟨hs,hsd⟩
  obtain ⟨t,ht,hmax⟩ := F.exists_max_image id ⟨s,ms⟩
  have tt : t ∈ T ∧ t ≤ z.d := (mem t).mp ht
  exact ⟨t,tt.1,⟨⟨z,hz,hsa.trans (hmax s ms)⟩,fun y hy => tt.2.trans (hm y (by simpa))⟩,
    z,hz, fun v hv hd => hmax v ((mem v).mpr ⟨hv,hd⟩)⟩

variable {bs : List Bin} {T : List ℝ} {h : ℝ → ℝ} {u : Item → ℝ}
variable {b c : Bin}

theorem paid_nonneg (hp : Pos b) (ha : Avail T b) (hr : Rate bs h) (hu : Cheap T h u) :
    0 ≤ paid u b := by
  apply Multiset.sum_nonneg
  intro v hv
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
  obtain ⟨t,_,_,_,he⟩ := (hu x (ha x hx)).1
  rw [he]
  exact mul_nonneg (mul_nonneg (by norm_num) (hr t).1) (hp x hx).le

theorem paid_item (hp : Pos b) (ha : Avail T b) (hr : Rate bs h) (hu : Cheap T h u)
    {x : Item} (hx : x ∈ b) : 4 * u x * x.s ≤ paid u b := by
  obtain ⟨r,rfl⟩ := exists_cons_of_mem hx
  have hh := Multiset.le_cons_self r x
  rw [paid_cons]
  exact le_add_of_nonneg_right (paid_nonneg (hp.sub hh) (ha.sub hh) hr hu)

theorem rate_lower (pair : bs.Pairwise Pair) (hr : Rate bs h)
    (hb : b ∈ bs) {v z : ℝ} (hv : Here b v)
    (hz : z ≤ 1/2) (h1 : z ≤ vol b) (h2 : z ≤ 1-vol b) : z ≤ h v := by
  rcases (hr v).2.2.2 with e|⟨a,ha,hat,e⟩
  · exact e.symm ▸ hz
  rw [e]
  by_cases hba : b = a
  · exact hba ▸ h1
  have : Std.Symm Pair := ⟨fun _ _ pp => pp.symm⟩
  linarith [(pair.forall hb ha hba).1 v hv hat]

def due (b : Bin) := 3 - 4 * vol b

/-- When c crosses the group's deadline threshold after b, the crossing item
pays for the smaller deficit. Its price may be evaluated at an earlier time. -/
theorem missed_charge (pair : bs.Pairwise Pair) (hr : Rate bs h)
    (hu : Cheap T h u) (hp : Pos bs.sum) (ha : Avail T bs.sum)
    (hb : b ∈ bs) (hc : c ∈ bs) (pm : Meet b c) {t D : ℝ}
    (bt : Here b t) (ct : Here c t) (cut : ∀ v ∈ T, v ≤ D → v ≤ t)
    (hm : Miss b c D) :
    min (due b) (due c) ≤ paid u c := by
  obtain ⟨x,hx,hd,⟨y,hy,hyx⟩,hn⟩ := hm
  have pc := hp.sub (within hc)
  have ac := ha.sub (within hc)
  obtain ⟨v,hv,hxa,hxd,hval⟩ := (hu x (ac x hx)).1
  have vt := cut v hv (hxd.trans hd)
  have bv : Here b v :=
    ⟨⟨y,hy,hyx.trans hxa⟩,fun a h' => vt.trans (bt.2 a h')⟩
  have hs : 1 < vol b + x.s := lt_of_not_ge (fun he =>
    hn ⟨he,fun a h' => hxa.trans (bv.2 a h')⟩)
  let z := min (1-vol b) (1-vol c)
  have hz : z ≤ 1-vol b := min_le_left _ _
  have hz' : z ≤ 1-vol c := min_le_right _ _
  have sum := pm t bt ct
  have rate := rate_lower pair hr hb bv (show z ≤ 1/2 by linarith) (by linarith) hz
  have arith : 4*z - 1 ≤ 4*h v*x.s := by
    have step := mul_le_mul_of_nonneg_right rate (pc x hx).le
    by_cases h0 : 0 ≤ z
    · linarith only [sq_nonneg (2*z-1), step,
        mul_le_mul_of_nonneg_left (show z ≤ x.s by linarith) h0]
    · linarith [mul_nonneg (hr v).1 (pc x hx).le]
  have hmin : min (due b) (due c) ≤ 4*z-1 := by
    unfold z due
    rcases le_total (1-vol b) (1-vol c) with h|h
    · rw [min_eq_left h]; exact min_le_of_left_le (by linarith)
    · rw [min_eq_right h]; exact min_le_of_right_le (by linarith)
  exact hmin.trans (arith.trans (hval ▸ paid_item pc ac hr hu hx))

theorem separate (pair : bs.Pairwise Pair) (hr : Rate bs h)
    (hu : Cheap T h u) (hp : Pos bs.sum) (ha : Avail T bs.sum)
    (hb : b ∈ bs) (hc : c ∈ bs) (pp : Pair b c) {t : ℝ}
    (bg : Group T t b) (cg : Group T t c) :
    min (due b) (due c) ≤ max (paid u b) (paid u c) := by
  obtain ⟨bt,x,hx,hb'⟩ := bg
  obtain ⟨ct,y,hy,hc'⟩ := cg
  let D := max x.d y.d
  have cut : ∀ v ∈ T, v ≤ D → v ≤ t := by
    intro v hv hd
    exact (le_max_iff.mp hd).elim (hb' v hv) (hc' v hv)
  rcases pp.2 D ⟨x,hx,le_max_left _ _⟩ ⟨y,hy,le_max_right _ _⟩ with hm|hm
  · exact le_max_of_le_right (missed_charge pair hr hu hp ha hb hc pp.1 bt ct cut hm)
  rw [min_comm]
  exact le_max_of_le_left (missed_charge pair hr hu hp ha hc hb pp.1.symm ct bt cut hm)

end OBP.EF
