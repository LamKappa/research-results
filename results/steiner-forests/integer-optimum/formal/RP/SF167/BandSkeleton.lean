import RP.SF167.BandStem
namespace R67.Net
noncomputable section
open Finset
open scoped Classical

variable {V E D : Type} [DecidableEq V] [DecidableEq E]
    {g : Net V E D} {N F G : Finset E} {A B C S T R X U L H : Finset V}
    {a b c r s t u z : ℚ} {x y v w : V} {i : E} {p : V → ℚ}
namespace Band
variable {q : V → V → ℚ} {m n k : ℕ} {d : Table g N p L}


theorem restrict_split (h : X ⊆ S ∪ T) : X ∩ S ∪ X ∩ T = X := by
  rw [← inter_union_distrib_left,inter_eq_left.mpr h]

theorem make_stem (hc : d.Covers) (b : ℚ) (h : g.RootCode N x X c)
    (hr : R ⊆ X) (hl : R ⊆ L) (hh : H ⊆ X) (hn : H.Nonempty) :
    Stem g N (d.arc b) p R b x H (reduced p R c) := by
  induction h generalizing R H with
  | @spot x X hs =>
    have h0 : g.rooted N x (insert x R) 0 := (RootCode.spot (g:=g) (N:=N)
      (hr.trans hs)).real.head
    have he : 1 ≤ H.card := card_pos.mpr hn
    exact ⟨x,R,Subset.refl _,0,h0,0,by omega,0,Wire.zero _ _ _ _ H (hh.trans hs),by simp⟩
  | @lift x y i S c he _ ih =>
    have hh' := (ih hr hl hh hn).carry he
    rwa [show reduced p R (g.cost i+c) = g.cost i + reduced p R c by unfold reduced; ring]
  | @fork x S T a c h1 h2 hdis ih ik =>
    have hR := restrict_split hr
    have hH := restrict_split hh
    have hL : R ∩ S ⊆ L := inter_subset_left.trans hl
    have hT : R ∩ T ⊆ L := inter_subset_left.trans hl
    have hds : Disjoint (R ∩ S) (R ∩ T) := hdis.mono inter_subset_right inter_subset_right
    have hdt : Disjoint (H ∩ S) (H ∩ T) := hdis.mono inter_subset_right inter_subset_right
    have he := reduced_union hds p a c
    rw [hR] at he
    rw [he]
    rcases (H ∩ S).eq_empty_or_nonempty with hS|hs
    · rw [hS,empty_union] at hH
      have hs' := ik (R:=R ∩ T) (H:=H) inter_subset_right hT
        (by rw [← hH]; exact inter_subset_right) hn
      have h0 := hs'.addLow (h1.real.sub (inter_subset_right (s₁:=R))) hds
      rwa [union_comm (R ∩ T),hR,add_comm] at h0
    rcases (H ∩ T).eq_empty_or_nonempty with ht|ht
    · rw [ht,union_empty] at hH
      have hs' := ih (R:=R ∩ S) (H:=H) inter_subset_right hL
        (by rw [← hH]; exact inter_subset_right) hn
      have h0 := hs'.addLow (h2.real.sub (inter_subset_right (s₁:=R))) hds.symm
      rwa [hR] at h0
    · have s1 := ih inter_subset_right hL inter_subset_right hs
      have s2 := ik inter_subset_right hT inter_subset_right ht
      have h0 := Stem.branch R hc (s1.pool hL) (s2.pool hT) hdt
      rwa [hH] at h0

variable [Fintype V]
/-- The low-band network for m high claims and one additional terminal
needs at most 2m+1 steps. Endpoints may coincide with each other or
with earlier/current prize sites. -/
theorem skeleton (hc : d.Covers) (b : ℚ) (hr : R ⊆ L)
    (h : g.rooted N x (insert y (H ∪ R)) c) :
    ∃ n : ℕ, n ≤ 2*H.card+1 ∧
      Wire g N (d.arc b) x (insert y H) n (reduced p R c + (n:ℚ)*margin b) := by
  obtain ⟨a,ha,h1⟩ := h.code
  have hs := make_stem hc b h1 (subset_union_right.trans (subset_insert _ _)) hr
    (insert_subset_insert y subset_union_left) (insert_nonempty _ _)
  obtain ⟨n,hn,hw⟩ := (hs.pool hr).close hc
  exact ⟨n,by have := card_insert_le y H; omega,hw.relax (Subset.refl _) le_rfl
    (by unfold reduced; linarith only [ha])⟩

end Band
end
end R67.Net
