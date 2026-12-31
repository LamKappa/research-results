import BOne.Populate

/-! The layers of a site are the digits of one signed bucket word.
A site with no active colours has a single aggregated weight, even
if its number of different keys is very large. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 8400
set_option synthInstance.maxSize 12288
open scoped Classical
namespace BOne.Window
open Word3 Word3.Rank.Packed Finset
variable {κ p m k w U : ℕ} [hp : Fact p.Prime] {T : Setup.Rig κ p m k}

namespace Side
variable (s : Side) (r : Page T w U)
def paintOf (x : ℤ) := pack (Rank.tailMap r.b r.c r.P (s.vector r.D x))
def lookup (a : r.Key) (i : ℕ) := s.layer r i ⟨r.slot a,r.slot_lt a⟩

theorem key_at (a : r.Key) (j : Fin (s.count r)) :
    j ∈ Pockets.group (s.code r) 0 (r.slot a) ↔ s.coordinate r (s.row r j) = a := by
  rw [Pockets.belongs,code,r.slot_one.eq_iff]

theorem from_list (a : r.Key) (g : ℕ → ℤ) :
    ((Pockets.group (s.code r) 0 (r.slot a)).map
      fun i => (s.packet r).coeff i * g ((s.packet r).ink i)).sum =
    ∑ j ∈ s.keysOf r.D, if s.coordinate r j = a then s.massAt r j*g (s.paintOf r j) else 0 := by
  rw [←List.sum_toFinset _ (Pockets.nodup _ _ _),← sum_filter]
  refine sum_bij (fun i _ => s.row r i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    exact mem_filter.mpr ⟨s.in_keys r i,(s.key_at r _ i).mp (List.mem_toFinset.mp hi)⟩
  · exact fun _ _ _ _ h => s.distinct r h
  · intro j h
    obtain ⟨e,t⟩ := mem_filter.mp h
    obtain ⟨i,rfl⟩ := s.complete r j e
    exact ⟨i,List.mem_toFinset.mpr ((s.key_at _ _ _).mpr t),rfl⟩

theorem aggregate (a : r.Key) (g : ℕ → ℤ) :
    ∑ i ∈ range (p^Size.order), (s.lookup r a i).2 * g (s.lookup r a i).1 =
      ∑ j ∈ s.keysOf r.D, if s.coordinate r j = a then s.massAt r j*g (s.paintOf r j) else 0 :=
  ((s.packet r).functional (Pockets.group (s.code r) 0 (r.slot a))
    (Nat.pow_pos hp.out.pos) (s.pocket_cap r 0 _) g).trans (s.from_list r a g)

theorem represents (x : ℤ) (h : x ∈ s.keysOf r.D) :
    ∃ j < p^Size.order, (s.lookup r (s.coordinate r x) j).1 = s.paintOf r x := by
  obtain ⟨i,rfl⟩ := s.complete r x h
  exact (s.packet r).hit _ (Nat.pow_pos hp.out.pos) (s.pocket_cap _ _ _)
    i ((s.key_at _ _ _).mpr rfl)

theorem shade_ok (a : r.Key) (i : ℕ) : (s.lookup r a i).1 < p^r.c :=
  Pockets.read_bound (Nat.pow_pos hp.out.pos) _ _

end Side

def choose (n : ℕ) (f : ℕ → ℕ) (t : ℕ) :=
  ((List.range n).find? (fun i => f i == t)).getD 0

theorem chosen {n : ℕ} {f : ℕ → ℕ} {t : ℕ} (h : ∃ i < n, f i = t) :
    choose n f t < n ∧ f (choose n f t) = t := by
  unfold choose
  cases e : (List.range n).find? (fun i => f i == t) with
  | none =>
    obtain ⟨i,hi,hf⟩ := h
    exact False.elim (List.find?_eq_none.mp e i (List.mem_range.mpr hi) (beq_iff_eq.mpr hf))
  | some i =>
    have a := List.find?_some e
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some e),beq_iff_eq.mp a⟩

namespace Page
open Side
variable (r : Page T w U)

def dest (x : ℤ) :=
  choose (p^Size.order) (fun i => (dst.lookup r (dst.coordinate r x) i).1) (dst.paintOf r x)
theorem dest_eq (x : ℤ) (h : x ∈ r.D.target) :
    r.dest x < p^Size.order ∧
    (dst.lookup r (dst.coordinate r x) (r.dest x)).1 = dst.paintOf r x :=
  chosen (dst.represents r x h)

end Page
end BOne.Window
