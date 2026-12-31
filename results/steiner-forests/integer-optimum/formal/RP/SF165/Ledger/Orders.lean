import RP.SF165.Ledger.Chain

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

def Meets (g : Net V E D) (P F : Finset E) (h : History E)
    (T : Finset (Era V E)) (p : Finset V → D) (J K : Finset V) :=
  (∃ t,Diary.Meets (trace g P F T p t) J K) ∨ contacts g P F h T J K

variable (hp : Last g P F T p)
include hc hh hp

theorem thin : Thin univ (Meets g P F h T p) := by
  apply ((family hc hh hp).thin_three univ).weaken
  intro U _ W _ _ he
  left
  rcases he with he|he|he
  · exact Or.inl (Or.inl he)
  · left
    rcases on_record hc hh (aligned hc hp) he with he|he|he
    · obtain ⟨t,i,j,hne,r,hr,h₀,h₁,h₂,ht⟩ := he
      exact Or.inl ⟨t,i,j,hne,r,hr,h₀,⟨h₁.1,quota ..⟩,⟨h₂.1,quota ..⟩,ht⟩
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr he)
  · exact Or.inr he

omit hh hp hc in
theorem present (p : Finset V → D) (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (hi : word g U (p J) ≠ 0) (hj : J ∈ owners g P F (word g U)) :
    strikes g r U (wire g P F T p J) := by
  have hu' := (on_row hu |>.mp hi).2
  have ha : ∃ q ∈ T,0 < count g P F q J := ⟨_,hr,active_at hj hu⟩
  rcases mem_insert.mp hu' with hh|hh
  · exact ⟨false,by simpa [wire,post] using hh.symm⟩
  exact ⟨true,by simpa [wire,post,ha] using (mem_singleton.mp hh).symm⟩

omit hh hp hc in
theorem requestedBoth (hr : r ∈ T) (hu : U ∈ g.active r.old)
    (ho : owners g P F (word g U)={J,K}) (hne : J≠K)
    (hJ : word g U (p J) ≠ 0) (hK : word g U (p K) ≠ 0) :
    Meets g P F h T p J K := by
  have h₁ : J ∈ owners g P F (word g U) := by rw [ho];simp
  have h₂ : K ∈ owners g P F (word g U) := by rw [ho];simp
  obtain ⟨j,hj⟩ := present p hr hu hJ h₁
  obtain ⟨k,hk⟩ := present p hr hu hK h₂
  exact Or.inl ⟨r.finish,j,k,hne,r,hr,rfl,⟨active_at h₁ hu,quota ..⟩,
    ⟨active_at h₂ hu,quota ..⟩,U,hu,ho,hj,hk⟩

end
end R65.Ledger.Rails
