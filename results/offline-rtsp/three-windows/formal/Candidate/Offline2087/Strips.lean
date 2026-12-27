import Candidate.Offline2087.TableCache

namespace Offline2087.Price
def strip (a b : Nat) := (seq b).map (Col.mk a b)
theorem strips_to_family (a : Nat) (s : ∀ b, a ≤ b → b ≤ 30 → checkAll cache (strip a b)=true) :
    checkAll cache (family a) = true := by
  rw [checkAll,List.all_eq_true]
  intro x hx
  obtain ⟨b,h,m⟩ := List.mem_flatMap.mp hx
  obtain ⟨u,v⟩ := (seq_spec ..).mp h
  exact List.all_eq_true.mp (s b u v) x m

theorem family_to_grid (h : ∀ a : Nat, a ≤ 30 → checkAll cache (family a)=true) :
    Certified grid grid := by
  apply cache_ok.cert legal_grid legal_grid
  rw [checkAll,List.all_eq_true]
  intro x hx
  obtain ⟨a,q,p⟩ := List.mem_flatMap.mp hx
  have k := List.mem_range.mp q
  exact List.all_eq_true.mp (h a (by omega)) x p
end Offline2087.Price
