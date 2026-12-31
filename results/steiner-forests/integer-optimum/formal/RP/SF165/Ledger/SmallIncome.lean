import RP.SF165.Ledger.SmallRooms

namespace R65.Ledger
noncomputable section
open R67 R67.Era Finset R65.Public R65.Public.Meter
open scoped Classical
variable {V E D : Type} [Fintype V] [Fintype D] [DecidableEq E] [DecidableEq V]
    {g : Net V E D} {P F : Finset E} {h : History E} {Y : ℚ}
    {T : Finset (Era V E)} {r q : Era V E} {U W J K C S : Finset V} {x y : V} {d : D}
    {m : V → ℚ} {b : Finset V → Stop.Crown V} {ρ : D → ℕ}
    {Z : Finset (TrialID V E)}

open R67.Era.Season
variable [prec : Season.Precision] {a : Season.Scene g P F h Y T}
    {i j : Mask D} {o : Occ V E}

variable {p : Finset V → D} {adj : Finset V → ℚ} {n f : Occ V E → ℚ}
   {A B : Finset (Finset V)} 


variable (c : Public.Scene g P F h S m ρ Y T Z)
  (u : Public.Allocation g P F S m ρ T b)
  (hs : Seats a p adj n) (hr : r ∈ T)

variable (hc : a.usualGroup r C) (hn : major g P F h T r C = ∅)

omit prec in
theorem sum_floor {I : Type} {A : Finset I} (f : I → ℚ) (v : ℚ)
    (h : ∀ i ∈ A,v ≤ f i) : (A.card:ℚ)*v ≤ ∑ i ∈ A,f i := by
  have hh := sum_le_sum h
  rwa [sum_const,nsmul_eq_mul] at hh

omit prec in
theorem extra_floor {I : Type} {A B : Finset I} (f : I → ℚ) (v w : ℚ)
    (hb : B ⊆ A) (h₀ : ∀ i ∈ A,v ≤ f i) (h₁ : ∀ i ∈ B,w ≤ f i) :
    (A.card:ℚ)*v+B.card*(w-v) ≤ ∑ i ∈ A,f i := by
  classical
  have ht := sum_le_sum_of_subset_of_nonneg (f:=fun i => f i-v) hb
    (fun i hi _ => sub_nonneg.mpr (h₀ i hi))
  have hu := sum_floor f w h₁
  rw [sum_sub_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at ht
  linarith only [hu,ht]

theorem room_normal (hc : a.usualGroup r C) (hu : U ∈ localRows g r C) :
    a.normal r U := by
  unfold Season.Scene.normal
  rwa [(mem_filter.mp hu).2]

omit prec in
theorem alone_row (hh : ActualClock g P F h Y T) (hr : r ∈ T)
    (he : presentOwners g P F r C={J})
    (hu : U ∈ localRows g r C) :
    owners g P F (word g U)={J} := by
  have hs := local_person hh hr hu
  rw [he] at hs
  obtain ⟨K,hK⟩ := owner_nonempty (P:=P) (F:=F) (mem_filter.mp hu).1
  have h₁ := mem_singleton.mp (hs hK)
  exact Subset.antisymm hs (singleton_subset_iff.mpr (h₁ ▸ hK))

include hs hr hc hn
theorem group_minimum (hu : U ∈ localRows g r C) :
    Rate.pureBase ≤ n ⟨r,U⟩ ∧ (several g P F U → Cfg.φ ≤ n ⟨r,U⟩) ∧
    (heavy g P F r U → Cfg.a ≤ n ⟨r,U⟩) := by
  have h₀ := hs.ordinary r hr U (mem_filter.mp hu).1 (room_normal hc hu) (fun J hj hS => by
    have hm : J ∈ major g P F h T r C :=
      mem_filter.mpr ⟨local_person a.clock hr hu hj,hS⟩
    rw [hn] at hm
    exact notMem_empty _ hm)
  exact ⟨(by simpa only [Rate.pureBase,mul_comm Cfg.a] using h₀.1),h₀.2⟩

theorem room_three (hw : (localRows g r C).card=3)
    (hm : 1 < (presentOwners g P F r C).card) :
    2*Cfg.a+Cfg.doc ≤ ∑ U ∈ localRows g r C,n ⟨r,U⟩ := by
  have hnormal := fun U hu => group_minimum hs hr hc hn (U:=U) hu
  have h₀ := fun U hu => (hnormal U hu).1
  have he : (mingled g P F r C).Nonempty := by
    obtain ⟨J,hJ⟩ := card_pos.mp ((by decide : 0<1).trans hm)
    by_contra hh
    have hl := one_leader a.clock hr hw.le (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hh)) hJ
    rw [hl,card_singleton] at hm
    exact (lt_irrefl _ hm)
  obtain ⟨U,hu⟩ := he
  rcases two_cases a.clock hr hw.le hu with ht|ht
  · have hp := extra_floor (A:=localRows g r C) (B:={U}) (fun W => n ⟨r,W⟩) Rate.pureBase Cfg.a
      (singleton_subset_iff.mpr (mem_filter.mp hu).1) h₀
      (fun W hW => (mem_singleton.mp hW).symm ▸ (hnormal U (mem_filter.mp hu).1).2.2 ht)
    rw [hw,card_singleton,Nat.cast_ofNat,Nat.cast_one] at hp
    exact (by decide +kernel : 2*Cfg.a+Cfg.doc ≤ 3*Rate.pureBase+1*(Cfg.a-Rate.pureBase)).trans hp
  have hp := extra_floor (A:=localRows g r C) (B:=mingled g P F r C)
    (fun W => n ⟨r,W⟩) Rate.pureBase Cfg.φ (filter_subset ..) h₀
    (fun W hW => (hnormal W (mem_filter.mp hW).1).2.1 (mem_filter.mp hW).2)
  rw [hw,Nat.cast_ofNat] at hp
  have hz := mul_le_mul_of_nonneg_right (show (2:ℚ) ≤ (mingled g P F r C).card by exact_mod_cast ht)
    (show 0 ≤ Cfg.φ-Rate.pureBase by decide +kernel)
  linarith only [hp,hz,show 2*Cfg.a+Cfg.doc ≤ 3*Rate.pureBase+2*(Cfg.φ-Rate.pureBase) by decide +kernel]

end
end R65.Ledger
