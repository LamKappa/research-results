import Candidate.BitLocate
namespace OnlineRTSP.Bit
open Stack
variable {k : Nat}

def capacity (d : Data k) (r : Calendar k) :=
  k+1+width (distances d)+width ((List.finRange k).map d.work)+width ((List.finRange k).map r)

theorem dimension (d : Data k) (r : Calendar k) : Controlled d r (capacity d r) := by
  unfold capacity;constructor
  · omega
  · intro x y
    have h := List.mem_of_getElem? (flat_loc d x y)
    have := width_mem h;have := (rwidth (d.dist x y)).1;omega
  · intro i
    have m : d.work i ∈ (List.finRange k).map d.work :=
      List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    have := width_mem m;have := (rwidth (d.work i)).1;omega
  · intro i
    have m : r i ∈ (List.finRange k).map r := List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩
    have := width_mem m;have := (rwidth (r i)).1;omega

theorem size_short (l : Log k) : Short (width (entries l)) l := by
  constructor
  · have h := width_length (entries l)
    rw [entries,List.length_map] at h;unfold entries;omega
  · intro e h
    have t : flatAction e ∈ entries l := List.mem_map.mpr ⟨_,h,rfl⟩
    have q := width_mem t
    rw [flatAction,width_pair] at q
    have := (rwidth e.atTime).1;omega

theorem width_small (a : Nat) : width a ≤ 4*a+5 := by
  have b := (width_nat a).2;unfold digits at b
  have := Nat.log2_le_self a;omega

theorem width_location (v : Site k) : width (tagSite v) ≤ 4*k+5 := by
  have h : tagSite v ≤ k := by cases v <;> rw [tagSite] <;> omega
  have := width_small (tagSite v);omega

theorem show_entries {l : Log k} {b : Nat} (short : Short b l) :
    width (entries l) ≤ (8*b+8*k+14)*b+1 := by
  have h : ∀ a ∈ entries l, width a ≤ 8*b+8*k+13 := by
    intro a m
    obtain ⟨e,hit,rfl⟩ := List.mem_map.mp m
    rw [flatAction,width_pair]
    have := short.stamps e hit
    have := (rwidth e.atTime).2
    have := width_small (tagAct e.item)
    have := tag_bound e.item
    omega
  have p := width_list h
  rw [entries,List.length_map] at p
  exact Nat.le_trans p (Nat.add_le_add (Nat.mul_le_mul_left _ short.count) (Nat.le_refl _))

theorem short_initial (l v : Log k) : Short (width (entries (l++v))) l :=
  (size_short (l++v)).of_head

variable {I : Type} {n m : I → Nat} {s : I → Expr} {d : ∀ i, Data (m i)}
    {r : ∀ i, Calendar (m i)} {w : ∀ i, Log (m i)}

theorem Access.cap (h : Access n s m d r) :
    Bounded n (fun i => capacity (d i) (r i)) :=
  ((((h.dim.bound.plus (Bounded.const n 1)).plus h.dist.bound).plus h.jobs.bound).plus h.dates.bound)

def Script (n : I → Nat) (s : I → Expr) (w : ∀ i, Log (m i)) :=
  Display n s w (fun _ => flatAction)

theorem Script.values (h : Script n s w) : Ready n s (fun i => entries (w i)) := h

theorem Script.list (h : Script n s w) : Display n s w (fun _ => flatAction) := h

theorem Script.pull (h : Script n s w) {J : Type} (p : J → I) {z : J → Expr}
    (ctx : Ready (fun j => n (p j)) z (fun j => s (p j))) :
    Script (fun j => n (p j)) z (fun j => w (p j)) := h.list.pull p ctx

theorem Script.join {l : ∀ i, Log (m i)} (h : Script n s w) (g : Script n s l) :
    Script n s (fun i => w i++l i) :=
  (h.values.append g.values).same (a':=fun i => entries (w i++l i)) (fun _ => List.map_append.symm)

end OnlineRTSP.Bit
