import Evidence.Pass
import Evidence.PrimeSetup
import Evidence.ControlBase

/-! Suffix slots and shared pages. A page handles every request of a
single dyadic width. Only lists, arrays, words and integer registers
are execution data. Indexed tables are fully materialized before use. -/
namespace Evidence.Band
open RealT4 RealT4.AP RealT4.Machine MinPlus
noncomputable section

abbrev Factory := (p : ℕ) → [Fact p.Prime] → ZMod p → Transform p

def Correct (T : Factory) : Prop :=
  ∀ p [_hp : Fact p.Prime], Odd p → ∀ g : ZMod p,
    IsPrimitiveRoot g (p-1) → ∃ M, Laws g (T p g) M

structure Page where
  ids : Machine.Tree ℕ
  rows : ℕ
  values : Results

def blank : Page := ⟨.empty,0,#[]⟩

def page (T : Factory) (u D qlen : ℕ) (X : List Left) (Y : List Right)
    (ts : List Query) : Run Page :=
  let a := PrimeSetup.run (qlen/D)
  letI : Fact a.val.1.Prime := ⟨(PrimeSetup.correct (qlen/D)).1⟩
  let f := T a.val.1 (a.val.2 : ZMod a.val.1)
  let s := a.val.1-1
  let m := directory (AP.depth u) (nameList D ts)
  let ans := pass f u D (lookup (AP.depth u) s m) X Y ts
  ⟨⟨m,s,ans.val⟩,a.cost + ans.cost⟩

def get (u D : ℕ) (w : Page) (q : Query) :=
  result w.values (lookup (AP.depth u) w.rows w.ids q.1) (slotOf D q)

def index (u : ℕ) (a : Array Page) (q : Query) :=
  let i := (q.2.2+1).log2
  get u (2^i) (atD a i blank) q

/-- Suffix labelling uses the verified short-word trie traversal in
tagP. Each page has a single construction and its reads are shared. -/
def solve (T : Factory) : MinPlus.Control.Engine := fun u X Y Q =>
  let tags := Machine.run tagP (AP.depth u,Q)
  let t := (List.range (levels Q.length)).map fun i => page T u (2^i) Q.length X Y tags
  let a := (t.map Run.val).toArray
  let answers := tags.map (index u a)
  let tagTicks := 50+Q.length*(203+AP.depth u*260)
  ⟨answers,(t.map Run.cost).sum +
    (tagTicks + 8*Q.length+levels Q.length+10) * visit u 0⟩

variable {T : Factory} {u : ℕ} {X : List Left} {Y : List Right} {Q : List Ask}

structure UnitRecords (u : ℕ) (X : List Left) (Y : List Right) (Q : List Ask) : Prop where
  ok : RawOK u 1 X Y Q
  left : ∀ x ∈ X, x.2.2.2 = 1
  right : ∀ y ∈ Y, y.2.2 = 1

theorem printed (hu : UnitRecords u X Y Q) :
    Machine.run tagP (AP.depth u,Q) = tag Q :=
  (tag_runs (layout u) Q (fun q h => (hu.ok.qf q h).1.trans (fits_lim u))
    (hu.ok.ql.trans (fits_lim u))).exact

theorem page_ok (hT : Correct T) (hu : UnitRecords u X Y Q)
    {q : Query} (hq : q ∈ tag Q)
    (size : ∀ p : ℕ, Q.length / bandOf q < p →
       0 ≤ rawAnswer X Y (bare q) 0 ∧ rawAnswer X Y (bare q) 0 < p) :
    get u (bandOf q) (page T u (bandOf q) Q.length X Y (tag Q)).val q =
      rawAnswer X Y (bare q) 0 := by
  let D := bandOf q
  let r := Q.length/D
  let a := PrimeSetup.run r
  let p := a.val.1
  let g := (a.val.2 : ZMod p)
  obtain ⟨hp,ho,hr,_,_,hg⟩ := PrimeSetup.correct r
  let inst : Fact p.Prime := ⟨hp⟩
  have hb := hu.ok.qBand hq
  have hl : r < p := lt_of_le_of_lt (le_max_right 2 r) hr
  have hs : p ≤ 2^(u+2) := by
    have hx : p ≤ 4*r := PrimeSetup.short hb.r_pos
    have hn : r ≤ 2^u := hb.r_le.trans hu.ok.ql
    rw [pow_add]; omega
  have G : Group u (p-1) D X Y Q :=
    ⟨hu.ok,hb.pos,Nat.le_sub_one_of_lt hl,hu.left,hu.right⟩
  obtain ⟨M,hM⟩ := hT p ho g hg
  have he : q ∈ jobs D Q := List.mem_filter.mpr ⟨hq,band_hit q⟩
  have hm := compute_ok G hM hg hs he (size p hl)
  simp only [page,get,pass_eq]
  exact hm

theorem solve_ok (hT : Correct T) (hu : UnitRecords u X Y Q)
    (size : ∀ q ∈ tag Q, ∀ p : ℕ, Q.length / bandOf q < p →
       0 ≤ rawAnswer X Y (bare q) 0 ∧ rawAnswer X Y (bare q) 0 < p) :
    (solve T u X Y Q).val = IntegerAP.solve u X Y Q := by
  simp only [solve,printed hu,IntegerAP.solve_eq hu.ok,List.map_map]
  conv => rhs; rw [← tag_forget Q,List.map_map]
  apply List.map_congr_left
  intro q hq
  have hi := level_upper ((slot_lt hq).trans_le (count_le Q q.1))
  change get u (bandOf q)
    (atD (table (levels Q.length) (fun i => (page T u (2^i) Q.length X Y (tag Q)).val))
    (q.2.2+1).log2 blank) q = _
  rw [table_get hi]
  exact page_ok hT hu hq (size q hq)

end
end Evidence.Band
