import Candidate.Offered
import Candidate.Slices

namespace OnlineRTSP.Deterministic

def numbered : Nat → List Request → Bool
  | _,[] => true
  | j,x::xs => x.menu.addr==j && numbered (j+1) xs

theorem indexed_word {r : Request} {rs : List Request} {ds : Delivery} {o : List Nat}
    {j : Nat} (num : numbered j rs = true) (h : booksValid rs ds = true)
    (m : r ∈ rs) (ord : Reachable r.menu.ask o) :
    j ≤ r.menu.addr ∧ ∃ pkg, ds[r.menu.addr-j]?=some pkg ∧ Supported r pkg o := by
  induction rs generalizing j ds with
  | nil => contradiction
  | cons a l ih =>
    cases ds with
    | nil => contradiction
    | cons u us =>
      rw [numbered,Bool.and_eq_true,beq_iff_eq] at num
      rw [booksValid,Bool.and_eq_true] at h
      rcases List.mem_cons.mp m with rfl|m
      · refine ⟨Nat.le_of_eq num.1.symm,u,?_,covers_actual h.1 ord⟩
        rw [num.1,Nat.sub_self];rfl
      · obtain ⟨le,p,atp,k⟩ := ih num.2 h.2 m
        refine ⟨by omega,p,?_,k⟩
        rw [show r.menu.addr-j=(r.menu.addr-(j+1))+1 by omega,List.getElem?_cons_succ,atp]

def allRequests : List Request := (requests 0 band0.branch) ++
    (requests 0 band1.branch) ++
    (requests 0 band2.branch) ++
    (requests 0 band3.branch) ++
    (requests 0 band4.branch) ++
    (requests 0 band5.branch) ++
    (requests 0 band6.branch) ++
    (requests 0 band7.branch) ++
    (requests 0 band8.branch) ++
    (requests 1 band9.branch) ++
    (requests 1 band10.branch) ++
    (requests 1 band11.branch) ++
    (requests 1 band12.branch) ++
    (requests 1 band13.branch) ++
    (requests 1 band14.branch) ++
    (requests 1 band15.branch) ++
    (requests 1 band16.branch) ++
    (requests 1 band17.branch) ++
    (requests 2 band18.branch) ++
    (requests 2 band19.branch) ++
    (requests 2 band20.branch) ++
    (requests 2 band21.branch) ++
    (requests 2 band22.branch) ++
    (requests 2 band23.branch) ++
    (requests 2 band24.branch) ++
    (requests 2 band25.branch) ++
    (requests 2 band26.branch) ++
    (requests 3 band27.branch) ++
    (requests 3 band28.branch) ++
    (requests 3 band29.branch) ++
    (requests 3 band30.branch) ++
    (requests 3 band31.branch) ++
    (requests 3 band32.branch) ++
    (requests 3 band33.branch) ++
    (requests 3 band34.branch) ++
    (requests 3 band35.branch) ++
    (requests 3 band36.branch) ++
    (requests 3 band37.branch)
def archive : Delivery := parcels0 ++
    parcels1 ++
    parcels2 ++
    parcels3 ++
    parcels4 ++
    parcels5 ++
    parcels6 ++
    parcels7 ++
    parcels8 ++
    parcels9 ++
    parcels10 ++
    parcels11 ++
    parcels12 ++
    parcels13 ++
    parcels14 ++
    parcels15 ++
    parcels16 ++
    parcels17 ++
    parcels18 ++
    parcels19 ++
    parcels20 ++
    parcels21 ++
    parcels22 ++
    parcels23 ++
    parcels24 ++
    parcels25 ++
    parcels26 ++
    parcels27 ++
    parcels28 ++
    parcels29 ++
    parcels30 ++
    parcels31 ++
    parcels32 ++
    parcels33 ++
    parcels34 ++
    parcels35 ++
    parcels36 ++
    parcels37

set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
theorem routed_addresses : numbered 0 allRequests = true := by decide +kernel

theorem aggregate_valid : booksValid allRequests archive = true :=
  books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (books_join (parcelCheck0) parcelCheck1) parcelCheck2) parcelCheck3) parcelCheck4) parcelCheck5) parcelCheck6) parcelCheck7) parcelCheck8) parcelCheck9) parcelCheck10) parcelCheck11) parcelCheck12) parcelCheck13) parcelCheck14) parcelCheck15) parcelCheck16) parcelCheck17) parcelCheck18) parcelCheck19) parcelCheck20) parcelCheck21) parcelCheck22) parcelCheck23) parcelCheck24) parcelCheck25) parcelCheck26) parcelCheck27) parcelCheck28) parcelCheck29) parcelCheck30) parcelCheck31) parcelCheck32) parcelCheck33) parcelCheck34) parcelCheck35) parcelCheck36) parcelCheck37

set_option maxHeartbeats 1000000 in
theorem aggregate_contains {w : Index} {z : RootBand} (m : z ∈ bands w)
    {r : Request} (p : r ∈ requests w.val z.branch) : r ∈ allRequests := by
  simp only [allRequests,List.mem_append]
  rcases choices w with rfl|rfl|rfl|rfl
  · simp only [bands,qa,roots0,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (p)))))))))))))))))))))))))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))))))))))))))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))))))))))))))))))))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))))))))))))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))))))))))))))))))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))))))))))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))))))))))))))))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))))))))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))))))))))))))))))))))))))
  · simp only [bands,qb,roots1,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))))))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))))))))))))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))))))))))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))))))))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))))))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))))))))))
  · simp only [bands,qc,roots2,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))))))))
  · simp only [bands,qd,roots3,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr p)))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inl (.inr p))))))
    · exact .inl (.inl (.inl (.inl (.inl (.inr p)))))
    · exact .inl (.inl (.inl (.inl (.inr p))))
    · exact .inl (.inl (.inl (.inr p)))
    · exact .inl (.inl (.inr p))
    · exact .inl (.inr p)
    · exact .inr p

def access (r : Request) (o : List Nat) :=
  (archive[r.menu.addr]?).bind (findWord o (scenarios r.menu.ask))

theorem access_valid {r : Request} {o : List Nat} (m : r ∈ allRequests)
    (reach : Reachable r.menu.ask o) :
    ∃ w, access r o = some w ∧
    (∀ a ∈ unpackCombo 16 w, 0 < coef a ∧ coef a ≤ 100000000000 ∧ allowedTag r o a = true) ∧
    0 < totalBits coef (unpackCombo 16 w) ∧
      totalBits coef (unpackCombo 16 w) ≤ 200000000000 := by
  obtain ⟨_,p,u,w,v,f⟩ := indexed_word routed_addresses aggregate_valid m reach
  rw [Nat.sub_zero] at u
  refine ⟨w,?_,f⟩
  rw [access,u];exact v

end OnlineRTSP.Deterministic
