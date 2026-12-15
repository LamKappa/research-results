import RealT4.Physical

noncomputable section
namespace RealT4.Machine.Phys
variable {M n m t p q : ℕ} {H : Heap} {a b c d : Data} {u v : Engine}

theorem On.relax (h : On M u a b n) (ht : n ≤ t) : On M u a b t :=
  fun _ _ s x => (h _ _ s x).relax ht

theorem On.one (h : On M u a b n) {f : Unary}
    (r : ∀ {H p}, Sound M H → At H p b → Done M H (f H p) d 1) :
    On M (un u f) a d (n+1) := by
  intro H p s x
  have hu := h H p s x
  exact (r hu.sound hu.resultAt).prior hu.grow hu.ticks le_rfl

theorem On.two (h : On M u a b n) (k : On M v a c m) {f : Binary}
    (r : ∀ {H p q}, Sound M H → At H p b → At H q c → Done M H (f H p q) d 1) :
    On M (bin u v f) a d (n+m+1) := by
  intro H p s x
  have hu := h H p s x
  have hv := k _ p hu.sound (x.ext hu.grow)
  exact (r hv.sound (hu.resultAt.ext hv.grow) hv.resultAt).prior
    (hu.grow.join hv.grow le_rfl) (Nat.add_le_add hu.ticks hv.ticks) le_rfl

theorem On.cond {g : Engine} {w : Bool} (h : On M g a (.flag w) n)
    (k : On M (if w then u else v) a d m) (ht : n+1+m ≤ t) :
    On M (choose g u v) a d t := by
  intro H p s x
  have hg := h H p s x
  have hb := k _ p hg.sound (x.ext hg.grow)
  simp only [choose,val_bool hg.resultAt]
  have he := hb.prior (hg.grow.relax (Nat.le_succ _))
    (Nat.add_le_add_right hg.ticks 1) ht
  cases w <;> exact he

theorem child_left [Fmt X] {t : Tree X} (s : Sound M H) (h : At H p (pack t)) :
    Done M H (childP false H p) (pack t.left) 1 := by
  cases t with
  | empty =>
    change At H p .nil at h
    cases h with | nil _ e => rw [childP,e]; exact out_nil s
  | tip x =>
    change At H p (.leaf (pack x)) at h
    cases h with | leaf _ e _ => rw [childP,e]; exact out_nil s
  | node l r =>
    change At H p (.pair (pack l) (pack r)) at h
    cases h with | pair _ e i _ => rw [childP,e]; exact retained s i

theorem child_right [Fmt X] {t : Tree X} (s : Sound M H) (h : At H p (pack t)) :
    Done M H (childP true H p) (pack t.right) 1 := by
  cases t with
  | empty =>
    change At H p .nil at h
    cases h with | nil _ e => rw [childP,e]; exact out_nil s
  | tip x =>
    change At H p (.leaf (pack x)) at h
    cases h with | leaf _ e _ => rw [childP,e]; exact out_nil s
  | node l r =>
    change At H p (.pair (pack l) (pack r)) at h
    cases h with | pair _ e _ j => rw [childP,e]; exact retained s j

theorem child_get [Fmt X] {t : Tree X} {z : X} (s : Sound M H)
    (h : At H p (pack t)) (hz : At H q (pack z)) :
    Done M H (getP H p q) (pack (t.get z)) 1 := by
  cases t with
  | empty =>
    change At H p .nil at h
    cases h with | nil _ e => rw [getP,e]; exact retained s hz
  | tip x =>
    change At H p (.leaf (pack x)) at h
    cases h with | leaf _ e y => rw [getP,e]; exact retained s y
  | node l r =>
    change At H p (.pair (pack l) (pack r)) at h
    cases h with | pair _ e _ _ => rw [getP,e]; exact retained s hz

theorem list_head [Fmt X] {l : List X} {z : X} (s : Sound M H)
    (h : At H p (pack l)) (hz : At H q (pack z)) :
    Done M H (headP H p q) (pack (l.headD z)) 1 := by
  cases l with
  | nil =>
    change At H p .nil at h
    cases h with | nil _ e => rw [headP,e]; exact retained s hz
  | cons a l =>
    change At H p (.pair (pack a) (pack l)) at h
    cases h with | pair _ e i _ => rw [headP,e]; exact retained s i

theorem list_tail [Fmt X] {l : List X} (s : Sound M H) (h : At H p (pack l)) :
    Done M H (tailP H p) (pack l.tail) 1 := by
  cases l with
  | nil =>
    change At H p .nil at h
    cases h with | nil hp e => rw [tailP,e]; exact retained s (.nil hp e)
  | cons a l =>
    change At H p (.pair (pack a) (pack l)) at h
    cases h with | pair _ e _ j => rw [tailP,e]; exact retained s j

theorem list_nil [Fmt X] {l : List X} (s : Sound M H) (h : At H p (pack l)) :
    Done M H (isNilP H p) (pack l.isEmpty) 1 := by
  cases l with
  | nil =>
    change At H p .nil at h
    cases h with | nil _ e => rw [isNilP,e]; exact out_bool s true
  | cons a l =>
    change At H p (.pair (pack a) (pack l)) at h
    cases h with | pair _ e _ _ => rw [isNilP,e]; exact out_bool s false

end RealT4.Machine.Phys
