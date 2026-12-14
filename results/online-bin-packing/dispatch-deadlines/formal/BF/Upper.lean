import BF.Deficit

/-! Group the minimum-deadline marks by actual offline bins, and use
ordinary Best-Fit on the surviving records of each group. -/
noncomputable section
namespace OBP.BF
open OBP.FF EF EF.Batch Multiset

def charge (x : Marked) := mass (bag x.bin)

theorem pack_price {n : ℕ} {s : Bin} (h : Pack n s) (hp : FF.Positive s) :
    mass (bag s) ≤ 17 * n := by
  induction h with
  | nil => simp [bag]
  | @add n s b hfit _ ih =>
    have pos : Positive (bag b) := by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
      exact hp x (mem_add.mpr (.inl hx))
    have v := offline pos hfit.1
    have k := ih (positive_sub hp (le_add_left _ _))
    rw [show bag (b+s) = bag b + bag s from Multiset.map_add ..,mass_add,Nat.cast_add,Nat.cast_one]
    linarith

theorem price_sum (l : List Marked) :
    (l.map charge).sum = mass (bag (l.map Marked.bin).sum) := by
  induction l with
  | nil => simp [bag]
  | cons x l ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih]
    unfold charge bag
    rw [Multiset.map_add,mass_add]

theorem one (l : List Marked) (proj : Project bf (l.map Marked.bin))
    {t : ℝ} (hc : Covers (marks l) t) :
    10*(l.length:ℝ) ≤ 10 + (l.map charge).sum := by
  have p := proj t _ (.refl _) (by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    exact (mark_prod _ _ hc x hx).here)
  have v := ordinary p
  rw [List.length_map,List.length_map,List.map_map,List.map_map] at v
  refine v.trans (add_le_add le_rfl (List.sum_le_sum ?_))
  intro x _
  have pos : Positive (bag x.bin) := by
    intro s hs
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hs
    exact x.pos _ hy
  exact mass_mono pos (map_le_map (filter_le _ _))

theorem combine {n : ℕ} {s : Bin} (h : Pack n s)
    (l : List Marked) (proj : Project bf (l.map Marked.bin)) (hm : marks l ≤ s) :
    10*(l.length:ℝ) ≤ 10*n + (l.map charge).sum := by
  induction h generalizing l with
  | nil =>
    cases l with
    | nil => simp
    | cons x l => simp [marks] at hm
  | @add n s b hf _ ih =>
    obtain ⟨a,c,ha,hc,sa,sc,hl,perm⟩ := split_parts l b s hm
    obtain ⟨t,ht⟩ := hf.2
    have first := one a (proj.sub (ha.map _)) (t:=t) (fun x hx => ht x (mem_of_le sa hx))
    have rest := ih c (proj.sub (hc.map _)) sc
    rw [hl,Nat.cast_add,Nat.cast_add,Nat.cast_one,(perm.map charge).sum_eq,
      List.map_append,List.sum_append]
    linarith

theorem upper : Upper := by
  intro A h xs hv
  have hp := positive_input hv
  obtain ⟨l,hl,hm,_⟩ := mark_all (A.run xs)
    (fun b hb => (A.good hv _ hb).1) (by rw [A.contents hv]; exact hp)
  have proj := projection (P:=bf) (A:=A) h hv
  rw [← hl] at proj
  rw [A.contents hv] at hm
  have v := combine (opt_pack hv) l proj hm
  rw [price_sum,hl,A.contents hv] at v
  rw [cost,← hl,List.length_map]
  linarith only [v,pack_price (opt_pack hv) hp]

end OBP.BF
