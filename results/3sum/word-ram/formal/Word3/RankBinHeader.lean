import Word3.RankDecode

/-! Physical layout of a B pass. 35–36 and 45,48–53 are persistent
descriptors. 41 is the accumulated score, 46–47 the coordinate ordinal
and remaining count. Coordinate registers start at 60. The input rows and
the projected type scratch lie in disjoint intervals. -/

namespace Word3.Rank.BinData
open Word3.Ram DotRam Packed Partition
variable {A : Type} {p d k s w v a b n t D c : ℕ} {m u : Store}

def fetch : Code :=
  Raw.next (.copy 54 50) <| Raw.next (.copy 55 52) (.atom (.copy 56 36))

def point : Code :=
  Raw.next (.const 0 0) <|
  Raw.next (.copy 2 51) <|
  Raw.next (.copy 3 52) <|
  Raw.next (.copy 4 36) <|
  .atom (.copy 14 35)

def evaluate (p k : ℕ) [Fact p.Prime] : Code :=
  .seq fetch (.seq (.loop 56 (sample k)) (.seq point (code p k)))

def cost (p k n : ℕ) := n*(k*68+141)+price p k n+140

structure Layout (A : Type) (p d : ℕ) where
  side : Side A
  digitsAt : ℕ
  typesAt : ℕ
  x : A → Dig p d

namespace Layout
variable (L : Layout A p d)
def count := L.side.items.length
def table := L.typesAt+L.count
def stop (k : ℕ) := endAt L.table (p^k) L.count
def term [DecidableEq A] [Fact p.Prime] (z : Frame d k) :=
  contribution L.side.items.toFinset L.x L.side.key L.count z

structure Fits (k s w : ℕ) : Prop where
  dim : 0 < d
  dimWord : d ≤ w
  word : s ≤ w
  width : width p k ≤ w
  square : L.count^2 ≤ w
  nth : (L.count+1)^k ≤ w
  space : L.stop k ≤ s
  digits : 60+k ≤ L.digitsAt
  pos : 60+k ≤ L.side.loc.positions
  tags : 60+k ≤ L.side.loc.tags
  posEnd : L.side.loc.positions+L.count ≤ L.typesAt
  tagsEnd : L.side.loc.tags+L.count ≤ L.typesAt
  digEnd : ∀ i ∈ L.side.items, L.digitsAt+L.side.pos i*d+d ≤ L.typesAt
  ids : ∀ i ∈ L.side.items, L.side.key i < L.count

structure Ready (m : Store) : Prop where
  hist : m 35 = L.table
  n : m 36 = L.count
  dim : m 45 = d
  one : m 48 = 1
  mat : m 49 = L.digitsAt
  pos : m 50 = L.side.loc.positions
  tags : m 51 = L.side.loc.tags
  tmp : m 52 = L.typesAt
  prime : m 53 = p
  posData : data m L.side.loc.positions L.side.items L.side.pos
  tagData : data m L.side.loc.tags L.side.items L.side.key
  values : ∀ i ∈ L.side.items, Block m (L.digitsAt+L.side.pos i*d) (L.x i)

def Safe (k j : ℕ) := (5 ≤ j ∧ j < 14) ∨ (22 ≤ j ∧ j < 37) ∨
  j = 45 ∨ (48 ≤ j ∧ j < 54) ∨ (60+k ≤ j ∧ (j < L.typesAt ∨ L.stop k ≤ j))

def Steady (k : ℕ) (m u : Store) : Prop := ∀ j, L.Safe k j → u j = m j

variable {L}

theorem Fits.start (h : L.Fits k s w) : 60+k ≤ L.typesAt :=
  h.pos.trans ((Nat.le_add_right _ _).trans h.posEnd)

theorem Fits.right (h : L.Fits k s w) : L.typesAt+L.count ≤ s := by
  have hh := h.space
  unfold stop endAt outBase table at hh
  omega

theorem Fits.bound (h : L.Fits k s w) : L.count+1 ≤ w := by
  have := h.start
  have := h.right
  have := h.word
  omega

theorem Ready.move (h : L.Ready m) (fit : L.Fits k s w) (e : L.Steady k m u) :
    L.Ready u := by
  have small (j) (hj : (22 ≤ j ∧ j < 37) ∨ j=45 ∨ (48≤j ∧ j<54)) : u j = m j :=
    e j (by unfold Safe;omega)
  have before (j) (hj : 60+k ≤ j) (hl : j < L.typesAt) : u j = m j :=
    e j (by unfold Safe;omega)
  refine ⟨(small _ (by decide)).trans h.hist,(small _ (by decide)).trans h.n,
    (small _ (by decide)).trans h.dim,(small _ (by decide)).trans h.one,
    (small _ (by decide)).trans h.mat,(small _ (by decide)).trans h.pos,
    (small _ (by decide)).trans h.tags,(small _ (by decide)).trans h.tmp,
    (small _ (by decide)).trans h.prime,?_,?_,?_⟩
  · exact data_move h.posData (fun j hj ht => before j (fit.pos.trans hj) (ht.trans_le fit.posEnd))
  · exact data_move h.tagData (fun j hj ht => before j (fit.tags.trans hj) (ht.trans_le fit.tagsEnd))
  intro i hi q
  have := fit.digEnd i hi
  have := fit.digits
  exact (before _ (by omega) (by omega)).trans (h.values _ hi q)

theorem fetch_run (I : Store) (r : ℕ) (h : L.Ready m) (fit : L.Fits k s w) :
    ∃ u, Run I r s w fetch m u 50 ∧ Fields u p d L.digitsAt L.side.loc.positions L.typesAt L.count ∧
      ∀ j, j < 54 ∨ 60 ≤ j → u j = m j := by
  have := fit.start
  have := fit.word
  have := fit.right
  have := fit.posEnd
  let v := set m 54 L.side.loc.positions
  let z := set v 55 L.typesAt
  let u := set z 56 L.count
  have r₁ : Run I r s w (.atom (.copy 54 50)) m v 16 :=
    atom_value (i := .copy 54 50) (z := ↑L.side.loc.positions)
      (by simp [Instr.access];omega) h.pos (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.copy 55 52)) v z 16 :=
    atom_value (i := .copy 55 52) (z := ↑L.typesAt)
      (by simp [Instr.access];omega) ((set_ne _ _ (by decide)).trans h.tmp)
      (by rw [Int.natAbs_natCast];omega)
  have r₃ : Run I r s w (.atom (.copy 56 36)) z u 16 :=
    atom_value (i := .copy 56 36) (z := ↑L.count)
      (by simp [Instr.access];omega)
      ((set_ne _ _ (by decide)).trans ((set_ne _ _ (by decide)).trans h.n))
      (by rw [Int.natAbs_natCast];omega)
  refine ⟨u,.seq r₁ (.seq r₂ r₃),?_,fun j hj => (set_ne _ _ (by omega)).trans
    ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)))⟩
  constructor <;> simp [u,z,v,Ram.set,h.dim,h.one,h.mat,h.prime]

theorem point_run (I : Store) (r : ℕ) (h : L.Ready m) (fit : L.Fits k s w) :
    ∃ u, Run I r s w point m u 84 ∧
      Input u L.table L.side.loc.tags L.typesAt L.count 0 ∧
      ∀ j, 5 ≤ j → j ≠ 14 → u j = m j := by
  have := fit.start
  have := fit.word
  have := fit.right
  have := fit.tagsEnd
  let v := set m 0 0
  let z := set v 2 L.side.loc.tags
  let a := set z 3 L.typesAt
  let b := set a 4 L.count
  let c := set b 14 L.table
  have r₁ : Run I r s w (.atom (.const 0 0)) m v 16 :=
    atom_value (i := .const 0 0) (z := 0) (by simp [Instr.access];omega) rfl (by simp)
  have r₂ : Run I r s w (.atom (.copy 2 51)) v z 16 :=
    atom_value (i := .copy 2 51) (z := ↑L.side.loc.tags)
      (by simp [Instr.access];omega) ((set_ne _ _ (by decide)).trans h.tags)
      (by rw [Int.natAbs_natCast];omega)
  have r₃ : Run I r s w (.atom (.copy 3 52)) z a 16 :=
    atom_value (i := .copy 3 52) (z := ↑L.typesAt)
      (by simp [Instr.access];omega) (by simp [Instr.value,z,v,Ram.set,h.tmp])
      (by rw [Int.natAbs_natCast];omega)
  have r₄ : Run I r s w (.atom (.copy 4 36)) a b 16 :=
    atom_value (i := .copy 4 36) (z := ↑L.count)
      (by simp [Instr.access];omega) (by simp [Instr.value,a,z,v,Ram.set,h.n])
      (by rw [Int.natAbs_natCast];omega)
  have r₅ : Run I r s w (.atom (.copy 14 35)) b c 16 :=
    atom_value (i := .copy 14 35) (z := ↑L.table)
      (by simp [Instr.access];omega) (by simp [Instr.value,b,a,z,v,Ram.set,h.hist])
      (by rw [Int.natAbs_natCast];unfold table;omega)
  refine ⟨c,.seq r₁ (.seq r₂ (.seq r₃ (.seq r₄ r₅))),?_,?_⟩
  · constructor <;> simp [c,b,a,z,v,Ram.set]
  intro j hj he
  exact (set_ne _ _ he).trans ((set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
    ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega)))))

end Layout
end Word3.Rank.BinData
