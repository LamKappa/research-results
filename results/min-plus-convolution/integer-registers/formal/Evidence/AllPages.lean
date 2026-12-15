import Evidence.PageCost

namespace Evidence.Band
open RealT4 RealT4.AP MinPlus
noncomputable section

theorem cost_of_pages (u n : ℕ) (a : levels n ≤ u+1) :
    levels n * perPage n u + perPage n u ≤ n*(u+10)^53 := by
  have h : 10^28 ≤ (u+10)^30 := by
    apply le_trans (show 10^28 ≤ 10^30 by decide)
    exact Nat.pow_le_pow_left (by omega) _
  rw [← Nat.succ_mul]
  calc
    _ ≤ (u+10)*((u+10)^30*n*(u+10)^22) := by
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right n h))
    _ = _ := by generalize u+10 = z; ring

theorem solve_cost {T : Factory} (ht : Priced T) {u n : ℕ} {X : List Left} {Y : List Right} {Q : List Ask}
    (hu : UnitRecords u X Y Q)
    (hx : X.length=n) (hy : Y.length=4*n) (hq : Q.length=n) (hn : 0<n) :
    (solve T u X Y Q).cost ≤ n*(u+10)^53 := by
  have hl : levels n ≤ u+1 := levels_bound (u:=u) (hq ▸ hu.ok.ql)
  apply le_trans _ (cost_of_pages u n hl)
  simp only [solve,List.map_map,printed hu,hq]
  refine Nat.add_le_add ?_ (final_scan hn hl)
  refine scans_sum (levels n) (fun i => (page T u (2^i) n X Y (tag Q)).cost) _ ?_
  intro i hi
  rw [← hq]
  exact price_page ht hu (hx.trans hq.symm) (by rw [hy,hq]) rfl
    (by positivity) (by rw [hq]; exact level_lower hi)

theorem product {T : Factory} (hc : Correct T) (ht : Priced T) : Control.Contract (solve T) (fun n u => n*(u+10)^53) := by
  intro f P Z C hf hs s h
  have hu : UnitRecords f.u (f.lefts s h) (f.rights s) (f.requests P Z C) := by
    refine ⟨Frame.legal hf hs s h,?_,?_⟩
    · intro x hx
      obtain ⟨_,_,_,_,rfl⟩ := grid_mem hx
      rfl
    · intro y hy
      obtain ⟨_,_,_,_,rfl⟩ := grid_mem hy
      rfl
  refine ⟨solve_ok hc hu (fun _ hq _ hp =>
    Frame.answer_lt_modulus hf hs hq hp s h),
    solve_cost ht hu ?_ ?_ ?_ (Control.one f)⟩
  · simp [Frame.lefts,Frame.n]
  · simp only [Frame.rights,grid_len,Frame.n]; ring
  · simp [Frame.requests]

end
end Evidence.Band
