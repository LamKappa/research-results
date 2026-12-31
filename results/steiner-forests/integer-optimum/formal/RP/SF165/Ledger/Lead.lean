import RP.SF165.Ledger.Wires
namespace R65.Ledger.Rails
noncomputable section
open R67 R67.Era R67.Era.Season R67.Era.Season.Tracks R67.Clusters Finset
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E}
    {Y s t : ℚ} {T : Finset (Era V E)} {r q : Era V E}
    {J J' K L U C : Finset V} {i : Mask D} {d : D}
    {p : Finset V → D} {u v w : Bool}
    (hc : ActualClock g P F h Y T) (hh : g.Progress P g.cost h)

variable (hp : Last g P F T p)
include hc hp

omit hc hp in
theorem engaged (p : Finset V → D) (J : Finset V)
    (ha : i (p J) ≠ 0) (hd : 2 ≤ (showing g r i).card) (u : Bool) :
    word g (post g r (wire g P F T p J u)) = i := by
  have he := (double_row hd ha).2
  have ha' : post g r (wire g P F T p J u) ∈ positions g r (p J) := at_title ..
  rw [he] at ha'
  exact (mem_filter.mp ha').2

theorem coupled (hr : r ∈ T) (_hu : U ∈ g.active r.old)
    (ho : owners g P F (word g U) = {J,L})
    (hy : r.finish ≤ age g P F T K) (he : J ≠ K)
    (ha : post g r (wire g P F T p K v) = U) : K = L := by
  have hx := (mem_filter.mp (owns hc hp hr ((age_test hc hr).mpr hy) v)).2
  rw [ha,ho] at hx
  exact mem_singleton.mp ((mem_insert.mp hx).resolve_left (Ne.symm he))

theorem before (hi : Interest g P F h T J L s i)
    (ht : s ≤ age g P F T K) (he : J ≠ K)
    (ha : ∀ r ∈ T,r.finish = s →
       post g r (wire g P F T p J u) = post g r (wire g P F T p K v)) : K=L := by
  obtain ⟨r,hr,rfl,hb⟩ := hi.double
  have hu := (age_test hc hr).mpr (Interest.ordering hc hi).1
  have hu' := (mem_filter.mp (owns hc hp hr hu u)).1
  have hx := engaged (P:=P) (F:=F) (T:=T) p J (hi.keeps _ (hp J ⟨r,hr,hu⟩)) hb u
  exact coupled hc hp hr hu' (hx.symm ▸ hi.whom) ht he (ha _ hr rfl).symm

theorem after (hi : Interest g P F h T J L s i)
    (hq : q ∈ T) (ht : s ≤ q.finish) (ha : 0 < count g P F q J) (u : Bool) :
    L ∈ owners g P F (word g (post g q (wire g P F T p J u))) := by
  have hd := hp J ⟨_,hq,ha⟩
  obtain ⟨r,hr,rfl,hb⟩ := hi.double
  obtain ⟨e,he,hj⟩ := owner_iff.mp
    (show L ∈ owners g P F i from hi.whom.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  have h₂ := here hc hp hq ha
  have h₃ := same_sites hb (hi.keeps _ hd) he (hc.nested hr hq ht).1 (at_title (P:=P) (F:=F) (T:=T) g q p J (u:=u))
  have h₄ := still_waits hc hr hq hb (hi.keeps _ hd) he h₂
  exact owner_iff.mpr ⟨e,(at_site h₄ h₃).2,hj⟩

end
end R65.Ledger.Rails
