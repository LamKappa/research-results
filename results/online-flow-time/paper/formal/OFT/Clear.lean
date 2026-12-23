module

public import OFT.Retiming

/-! Rational disjoint scales can be put on a shared integer clock.
The multiplier may depend on the finite witness and changes the base
list as well as the release times. -/
@[expose] public section

noncomputable section
namespace OFT
open Finset
open scoped Classical
universe u

def RationalGaps (g : Gaps) := ∀ x ∈ g, ∃ q : ℚ, x = q

theorem rat_time {x : ℝ} (hx : 0 ≤ x) (he : ∃ q : ℚ, x = q) :
    ∃ n : ℕ, 0 < n ∧ NatTime (n*x) := by
  obtain ⟨q,rfl⟩ := he
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr (by exact_mod_cast hx)
  have h := congrArg (fun r : ℚ => (r:ℝ)) q.mul_den_eq_num
  simp only [Rat.cast_mul,Rat.cast_natCast,Rat.cast_intCast] at h
  refine ⟨q.den,q.den_pos,q.num.toNat,?_⟩
  rw [mul_comm,h,←Int.cast_natCast,Int.toNat_of_nonneg hn]

theorem NatTime.left {x : ℝ} (h : NatTime x) (n : ℕ) : NatTime (n*x) := by
  obtain ⟨m,rfl⟩ := h;exact ⟨n*m,by simp⟩

theorem clear_finite (S : Finset ℝ)
    (h : ∀ x ∈ S, 0 ≤ x ∧ ∃ q : ℚ, x = q) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ S, NatTime (n*x) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,by decide,by simp⟩
  | @insert x S he ih =>
    obtain ⟨hx,hr⟩ := h _ (mem_insert_self ..)
    obtain ⟨m,hm,hmx⟩ := rat_time hx hr
    obtain ⟨n,hn,hy⟩ := ih (fun y e => h y (mem_insert_of_mem e))
    refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
    intro y he
    rw [Nat.cast_mul]
    rcases mem_insert.mp he with rfl|h'
    · rw [mul_comm (m:ℝ),mul_assoc]
      exact hmx.left n
    · rw [mul_assoc];exact (hy y h').left m

variable {ι : Type} [Fintype ι] {M : Menu ι} {ε C L : ℝ} {g : Gaps}

theorem clear_plan (hv : M.Valid false) (hs : M.Scales g ε)
    (hg : RationalGaps g) (hc : M.Clears) :
    ∃ n : ℕ, 0 < n ∧ (M.dilate n).Valid true := by
  let S := univ.biUnion fun i => (M.g i).toFinset
  have h : ∀ x ∈ S, 0 ≤ x ∧ ∃ q : ℚ, x = q := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    have he := List.mem_toFinset.mp hi
    refine ⟨((hv i).2.1 _ he).le,?_⟩
    obtain ⟨a,_,_,ha⟩ := hs i
    rw [ha] at he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp he
    obtain ⟨b,rfl⟩ := hg _ hy
    exact ⟨a*b,by simp⟩
  obtain ⟨n,hn,hf⟩ := clear_finite _ h
  have hh (i : ι) : Integral (scale n (M.g i)) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact hf _ (mem_biUnion.mpr ⟨i,mem_univ _,List.mem_toFinset.mpr hx⟩)
  refine ⟨n,hn,fun i => ⟨(hc _ hh i).nn,scale_pos (by exact_mod_cast hn : (0:ℝ)<n) (hv i).2.1,
    ?_,fun _ => ⟨hc _ hh i,hh _⟩⟩⟩
  change scale (n:ℝ) (M.g i) ≠ []
  simpa [scale] using (hv i).2.2.1

omit [Fintype ι] in
theorem Menu.Disjoint.dilate (h : M.Disjoint) {n : ℕ} (hn : 0 < n) :
    (M.dilate n).Disjoint := by
  intro i j hij x hx hy
  obtain ⟨a,ha,rfl⟩ := unscale_entry (g:=M.g i) (l:=(n:ℝ)) hx
  obtain ⟨b,hb,he⟩ := unscale_entry (g:=M.g j) (l:=(n:ℝ)) hy
  obtain rfl := mul_left_cancel₀ (show (n:ℝ) ≠ 0 by positivity) he
  exact h i j hij _ ha hb

omit [Fintype ι] in
theorem Menu.Scales.dilate (h : M.Scales g ε) (n : ℕ) :
    (M.dilate n).Scales (scale n g) ε := by
  intro i
  obtain ⟨a,ha,hb,he⟩ := h i
  refine ⟨a,ha,hb,?_⟩
  simp [Menu.dilate,he,scale,List.map_map,Function.comp_def,mul_left_comm]

theorem disjoint_integer (pg : Positive g) (ng : g ≠ [])
    (hg : RationalGaps g) (hε : 0 < ε) (hc : 0 ≤ C) (hL : LTerm g L) (h : C < L) :
    ∃ n : ℕ, 0 < n ∧ ∃ ι : Type, ∃ _ : Fintype ι, ∃ M : Menu ι,
      M.Valid true ∧ M.Scales (scale n g) ε ∧ M.Disjoint ∧ M.Hard.{u} true C := by
  obtain ⟨ι,ft,M,hv,hs,hd,he,hh⟩ := disjoint_synced.{u} pg ng hε hL h
  obtain ⟨n,hn,hi⟩ := clear_plan hv hs hg he
  exact ⟨n,hn,ι,ft,M.dilate n,hi,hs.dilate n,hd.dilate hn,hh.slots hc (by exact_mod_cast hn) hi⟩

end OFT
