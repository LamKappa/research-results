module

public import OFT.T5

/-! Auxiliary cases distinguishing the span, the prefix parameter,
and the exact ratio. All lists here are written in gap coordinates. -/
@[expose] public section

noncomputable section
namespace OFT
open scoped ENNReal
universe u

theorem equal_spacing (n : ℕ) {a d : ℝ} (hd : 0 < d) (ha : d ≤ a)
    {slot : Bool} (hi : slot = true → Integral (a::List.replicate n d)) (early : Bool) :
    Exact.{u} (fixed slot early (a::List.replicate n d)) ((a+(n:ℝ)*d)/a) := by
  have he := hd.trans_le ha
  have hm : MaxGap (a::List.replicate n d) ≤ a :=
    max_le le_rfl (maxGap_le he.le fun x hx => (List.mem_replicate.mp hx).2.le.trans ha)
  simpa [List.sum_replicate,nsmul_eq_mul] using
    T5_small.{u} (Positive.cons_iff.mpr ⟨he,rep_pos n hd⟩) hi hm early

theorem rho_snoc {g : Gaps} {d : ℝ} (pg : Positive g)
    (hd : 0 < d) (h : rho g ≤ 2) (hv : g.sum ≤ d) : rho (g++[d]) ≤ 2 := by
  have hp : Positive (g++[d]) := by
    intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact pg x h
    · rwa [List.mem_singleton.mp h]
  rw [rho]
  apply (Finset.sup'_le_iff ..).mpr
  intro u hu
  have hm := List.mem_toFinset.mp hu
  have he : [d].inits.tail = [[d]] := rfl
  rw [List.inits_append,he,List.map_cons,List.map_nil] at hm
  rcases List.mem_append.mp hm with h'|h'
  · exact (rho_ge ((List.mem_inits ..).mp h')).trans h
  · rw [List.mem_singleton.mp h',div_le_iff₀ (maxGap_pos hp (by simp)),List.sum_append,
      List.sum_singleton]
    linarith [le_maxGap (g:=g++[d]) (by simp : d ∈ g++[d])]

def doubling : ℕ → Gaps
  | 0 => [1,1]
  | n+1 => doubling n ++ [(doubling n).sum]

theorem doubling_facts (n : ℕ) :
    Positive (doubling n) ∧ (doubling n).length = n+2 ∧
    (doubling n).sum = (2:ℝ)^(n+1) ∧ rho (doubling n) = 2 ∧ [1,1] <+: doubling n := by
  have base : [1,1] <+: doubling n := by
    induction n with
    | zero => exact List.prefix_refl _
    | succ n ih => exact ih.trans (List.prefix_append ..)
  have hl : 2 ≤ rho (doubling n) := by
    simpa [MaxGap,one_add_one_eq_two] using rho_ge base
  induction n with
  | zero =>
    have hp : Positive [1,1] := by simp [Positive]
    have he : rho [1,1] ≤ 2 := (rho_iff hp (by norm_num)).mpr
      (by simpa using PrefixBound.of_length (g:=[1,1]) (m:=2) le_rfl)
    exact ⟨hp,rfl,by norm_num [doubling],le_antisymm he hl,base⟩
  | succ n ih =>
    have hpre : [1,1] <+: doubling n := by
      clear ih base hl
      induction n with
      | zero => exact List.prefix_refl _
      | succ n ih => exact ih.trans (List.prefix_append ..)
    have h2 : 2 ≤ rho (doubling n) := by simpa [MaxGap,one_add_one_eq_two] using rho_ge hpre
    obtain ⟨hp,hc,hs,hr,_⟩ := ih hpre h2
    have hd : 0 < (doubling n).sum := hs.symm ▸ (by positivity : (0:ℝ)<2^(n+1))
    refine ⟨?_,by simp [doubling,hc],?_,(rho_snoc hp hd hr.le le_rfl).antisymm hl,base⟩
    · intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact hp _ h
      · rwa [List.mem_singleton.mp h]
    · rw [doubling,List.sum_append,List.sum_singleton,hs,pow_succ (2:ℝ) (n+1)];ring

theorem equal_rho_distinct (slot early : Bool) :
    rho [2,1,1] = 2 ∧ rho [1,1,2] = 2 ∧
    Exact.{u} (fixed slot early [2,1,1]) 2 ∧ Exact.{u} (fixed slot early [1,1,2]) 3 := by
  have hi : Integral [2,1,1] := by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact ⟨2,by norm_num⟩
    · exact NatTime.one
  have hi' : Integral [1,1,2] := by
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact NatTime.one
    · exact ⟨2,by norm_num⟩
  have hp : Positive [2,1,1] := by norm_num [Positive]
  have hsp : rho [2,1,1] ≤ 2 := (rho_iff hp (by norm_num)).mpr
    (PrefixBound.of_span hp (by norm_num) (by norm_num))
  have hr := rho_ge (List.prefix_refl [2,1,1])
  norm_num [MaxGap] at hr
  have hr' := (doubling_facts 1).2.2.2.1
  norm_num [doubling] at hr'
  refine ⟨hsp.antisymm (by linarith),hr',?_,?_⟩
  · have he := T5_small.{u} (slot:=slot) hp (fun _ => hi) (by norm_num [MaxGap]) early
    norm_num at he;exact he
  · have hh : ladder 1 1 2 = [1,1,2] := rfl
    have he := ladder_exact.{u} (slot:=slot) 1 (by norm_num : (0:ℝ)<1)
      (by norm_num : (0:ℝ)<2) (fun _ => hh.symm ▸ hi') early
    rw [hh] at he;norm_num at he;exact he

end OFT
