import Candidate.Offers37
namespace OnlineRTSP.Deterministic

theorem check_all_bands (w : Index) {z : RootBand} (m : z ∈ bands w) :
    ∃ d : Delivery, booksValid (requests w.val z.branch) d = true := by
  rcases choices w with rfl|rfl|rfl|rfl
  · simp only [bands,qa,roots0,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨parcels0,parcelCheck0⟩
    · exact ⟨parcels1,parcelCheck1⟩
    · exact ⟨parcels2,parcelCheck2⟩
    · exact ⟨parcels3,parcelCheck3⟩
    · exact ⟨parcels4,parcelCheck4⟩
    · exact ⟨parcels5,parcelCheck5⟩
    · exact ⟨parcels6,parcelCheck6⟩
    · exact ⟨parcels7,parcelCheck7⟩
    · exact ⟨parcels8,parcelCheck8⟩
  · simp only [bands,qb,roots1,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨parcels9,parcelCheck9⟩
    · exact ⟨parcels10,parcelCheck10⟩
    · exact ⟨parcels11,parcelCheck11⟩
    · exact ⟨parcels12,parcelCheck12⟩
    · exact ⟨parcels13,parcelCheck13⟩
    · exact ⟨parcels14,parcelCheck14⟩
    · exact ⟨parcels15,parcelCheck15⟩
    · exact ⟨parcels16,parcelCheck16⟩
    · exact ⟨parcels17,parcelCheck17⟩
  · simp only [bands,qc,roots2,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨parcels18,parcelCheck18⟩
    · exact ⟨parcels19,parcelCheck19⟩
    · exact ⟨parcels20,parcelCheck20⟩
    · exact ⟨parcels21,parcelCheck21⟩
    · exact ⟨parcels22,parcelCheck22⟩
    · exact ⟨parcels23,parcelCheck23⟩
    · exact ⟨parcels24,parcelCheck24⟩
    · exact ⟨parcels25,parcelCheck25⟩
    · exact ⟨parcels26,parcelCheck26⟩
  · simp only [bands,qd,roots3,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨parcels27,parcelCheck27⟩
    · exact ⟨parcels28,parcelCheck28⟩
    · exact ⟨parcels29,parcelCheck29⟩
    · exact ⟨parcels30,parcelCheck30⟩
    · exact ⟨parcels31,parcelCheck31⟩
    · exact ⟨parcels32,parcelCheck32⟩
    · exact ⟨parcels33,parcelCheck33⟩
    · exact ⟨parcels34,parcelCheck34⟩
    · exact ⟨parcels35,parcelCheck35⟩
    · exact ⟨parcels36,parcelCheck36⟩
    · exact ⟨parcels37,parcelCheck37⟩

/-- Selection and availability of the exact multipliers. Numerical separation
    is a different obligation. The row is looked up *after* the observed order. -/
theorem dispatch_actual {α : Type} {w : α → Rat} {ids : List α} (nn : ∀ i, 0 ≤ w i)
    (un : sumOn ids w = 1) {x : Rat} (lo : 0 ≤ x) (hi : x ≤ 45/100) (sigma A : Rat) :
    let l := Batch.pack w ids
    let m := point w l
    let j := active m
    let one := singleton (buckets l j)
    ∃ z ∈ bands j, ∃ q d, pickCell x m = some q ∧
      Certification j.val x m (z.branch.boxes z.range (roots j)) q ∧
      booksValid (requests j.val z.branch) d = true ∧
      (let r := activeRequest j.val q.1 one sigma A
       r.menu.ask ≤ 3 ∧
       (∀ i : Index, i.val < r.menu.ask → singleton (buckets l i) = true) ∧
       ∀ o, Reachable r.menu.ask o → ∃ pkg ∈ d, Supported r pkg o) := by
  intro l m j one
  have ord : Ordered m := pack_ordered nn un
  obtain ⟨z,q,sel,mz,c⟩ := pickCell_spec ord x lo hi
  obtain ⟨d,ok⟩ := check_all_bands j mz
  have wch := allowed_watch nn un (c:=q.1) (x:=x) sigma A c.2.2.1
  refine ⟨z,mz,q,d,sel,c,ok,wch.1,wch.2,?_⟩
  intro o reach
  exact actual_exists ok _ (request_scope c.1 one sigma A) o reach

end OnlineRTSP.Deterministic
