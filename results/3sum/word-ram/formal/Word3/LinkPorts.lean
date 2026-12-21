import Word3.LinkWalk

/-! A fixed eight-word table descriptor. Consecutive fields are source,
length, links, trie base, depth, last node, query key and answer. The first
six fields are unchanged during read-only queries. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

def moves : List (ℕ × ℕ) → Code
  | [] => .skip
  | (i,j)::xs => .seq (.atom (.copy i j)) (moves xs)

def moved (m : Store) : List (ℕ × ℕ) → Store
  | [] => m
  | (i,j)::xs => moved (Ram.set m i (m j)) xs

theorem moves_run (xs : List (ℕ × ℕ))
    (h : ∀ r ∈ xs, r.1 < D.words ∧ r.2 < D.words) (hw : Fits D.limit m) :
    ∃ t, Run D.input D.length D.words D.limit (moves xs) m (moved m xs) t ∧
      t ≤ 1+17*xs.length ∧ Fits D.limit (moved m xs) := by
  induction xs generalizing m with
  | nil => exact ⟨1,.skip,by decide,hw⟩
  | cons x xs ih =>
    rcases x with ⟨i,j⟩
    have hr : Run D.input D.length D.words D.limit (.atom (.copy i j))
        m (Ram.set m i (m j)) 16 := .atom (h _ List.mem_cons_self) (hw j)
    obtain ⟨t,q,hq,w⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr)) (hr.safe hw)
    exact ⟨_,hr.seq q,by rw [List.length_cons];omega,w⟩

theorem moved_outside (xs : List (ℕ × ℕ)) (m : Store) (j : ℕ)
    (h : ∀ r ∈ xs, j ≠ r.1) : moved m xs j = m j := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    exact (ih _ (fun r hr => h r (List.mem_cons_of_mem _ hr))).trans
      (set_ne _ _ (h _ List.mem_cons_self))

structure Spec where
  a : ℕ
  s : ℕ
  C : ℕ
  B : ℕ
  d : ℕ
  N : ℕ
  code : ℕ → ℕ

variable (q : Spec)

def cursor (a : ℕ) : Cursor := ⟨a+2,a+7⟩

def Spec.stop (q : Spec) := endAt q.B q.d q.N

structure Valid (D : Device) : Prop where
  lo : 18 ≤ q.a
  regs : q.a + 8 ≤ q.s
  region : Space D q.s q.C q.B q.d q.N
  extra : q.stop ≤ D.words
  codes : Batch.Data D q.d q.N q.code label

structure Inputs (m : Store) : Prop where
  source : m q.a = q.s
  count : m (q.a+1) = q.N
  link : m (q.a+2) = q.C
  root : m (q.a+3) = q.B
  depth : m (q.a+4) = q.d

structure Opened (D : Device) (t : Directory) (m : Store) : Prop extends Inputs q m where
  room : Valid q D
  top : m (q.a+5) = t.top
  placed : Placed D q.C q.B q.d q.N q.code t m

def Preserves (q : Spec) (m n : Store) :=
  (∀ j, q.a ≤ j → j < q.a+6 → n j = m j) ∧
  (∀ j, q.C ≤ j → j < q.stop → n j = m j)

variable {q}

theorem Valid.bounds (h : Valid q D) :
    18 ≤ q.a ∧ q.a+8 ≤ q.s ∧ q.s+2*q.N ≤ q.C ∧
    q.C+2*(q.N+1) ≤ q.B ∧ q.B ≤ D.words ∧ D.words ≤ D.limit :=
  ⟨h.lo,h.regs,h.region.records,h.region.slots,h.region.tree.high.1,h.region.tree.high.2.2⟩

theorem Valid.cursor (h : Valid q D) : Legal (Link.cursor q.a) q.C := by
  obtain ⟨a,b,c,_⟩ := h.bounds
  constructor <;> simp only [Link.cursor] <;> omega

theorem Opened.keep (h : Opened q D t m) (e : Preserves q m n) :
    Opened q D t n := by
  have a := e.1
  exact ⟨⟨(a _ le_rfl (by omega)).trans h.source,
      (a _ (by omega) (by omega)).trans h.count,
      (a _ (by omega) (by omega)).trans h.link,
      (a _ (by omega) (by omega)).trans h.root,
      (a _ (by omega) (by omega)).trans h.depth⟩,
    h.room,(a _ (by omega) (by omega)).trans h.top,h.placed.lift e.2⟩

def args (a : ℕ) : List (ℕ × ℕ) :=
  [(0,a+3),(6,a+1),(7,a),(16,a+4),(17,a+2)]

def ask (a : ℕ) : List (ℕ × ℕ) :=
  [(0,a+3),(1,a+5),(2,a+6),(3,a+4),(17,a+2)]

theorem initial_args (v : Valid q D) (h : Inputs q m) :
    Header q.B q.C q.d q.s q.N (moved m (args q.a)) := by
  have lo := v.lo
  constructor <;>
    simp [args,moved,Ram.set,h.root,h.count,h.source,h.depth,h.link,
      show q.a ≠ 0 by omega,show q.a ≠ 6 by omega,
      show q.a+2 ≠ 6 by omega,show q.a+2 ≠ 7 by omega,
      show q.a+2 ≠ 16 by omega,show q.a+4 ≠ 6 by omega,
      show q.a+4 ≠ 7 by omega]

theorem query_args (h : Opened q D t m) (key : m (q.a+6) = z) :
    Lookup q.B q.C q.d z t (moved m (ask q.a)) := by
  have lo := h.room.lo
  constructor <;>
    simp [ask,moved,Ram.set,h.root,h.depth,h.link,h.top,key,
      show q.a ≠ 0 by omega,show q.a+2 ≠ 3 by omega]

theorem args_frame (a : ℕ) (m : Store) (i : ℕ) (hi : 18 ≤ i) :
    moved m (args a) i = m i :=
  moved_outside _ _ _ (by
    rintro r hr
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega)

theorem ask_frame (a : ℕ) (m : Store) (i : ℕ) (hi : 18 ≤ i) :
    moved m (ask a) i = m i :=
  moved_outside _ _ _ (by
    rintro r hr
    simp only [ask,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega)

end Word3.Probe.Link
