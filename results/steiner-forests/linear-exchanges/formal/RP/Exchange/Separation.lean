import RP.Exchange.Locality
import Mathlib.Tactic.Tauto

/-! An ordinary terminal with no new edge needs one of the two
adjacent stem edges. This gives an integral lower bound on any support. -/
namespace Exchange
open Finset
open scoped Classical
noncomputable section

variable {d b n : ℕ} (R : Finset (Old d b n)) (A : Finset (Leaf d b n))
    (i : Arm d b) (j : Fin n)
def zone (v : Vertex d b n) : Prop :=
  v = terminal (i,.inl j) ∨ v = node (sp i j.castSucc)

theorem zone_old (h₁ : sp i j.castSucc ∈ R) (h₂ : sp i j.succ ∈ R) :
    ∀ e ∉ R, zone i j (node e) = zone i j (parent e) := by
  rintro ⟨i',p|t|a⟩ he
  · have hn : ¬ (i' = i ∧ p = j.castSucc) := by
      rintro ⟨rfl,rfl⟩;exact he h₁
    have hn' : ¬ (i' = i ∧ p = j.succ) := by
      rintro ⟨rfl,rfl⟩;exact he h₂
    change zone i j (node (sp i' p)) = zone i j (up i' p)
    by_cases hp : p.val = 0
    · simp [zone,node,sp,leafId,terminal,up,hp,root,hn]
    rw [up,dite_eq_right hp]
    have hl : ¬ (i' = i ∧ (⟨p.val-1,by omega⟩ : Stem n) = j.castSucc) := by
      rintro ⟨hi,h⟩
      apply hn'
      refine ⟨hi,Fin.ext ?_⟩
      have hh := congrArg Fin.val h
      simp at hh
      simp
      omega
    simp [zone,node,sp,leafId,terminal,hn,hl]
  · simp [zone,node,sp,leafId,terminal,parent,atPos]
  · simp [zone,node,sp,leafId,terminal,parent,atPos,Ne.symm (Fin.castSucc_ne_last j)]

theorem zone_new (h : (i,Sum.inl j) ∉ A) (g : Diagram d b n) :
    ∀ x ∈ A, zone i j (terminal x) = zone i j (center (g.supplier x)) := by
  rintro ⟨i',t⟩ ht
  have hh : ¬ (i' = i ∧ t = Sum.inl j) := by rintro ⟨rfl,rfl⟩; exact h ht
  simp [zone,terminal,node,leafId,sp,center,hh]

def saved := univ.filter fun p : Stem n => sp i p ∉ R
def ordinaryUnbought := univ.filter fun j : Fin n => (i,Sum.inl j) ∉ A
def terminalUnbought := univ.filter fun t : Tip n => (i,t) ∉ A

theorem kept_count : (saved R i).card + missingStem R i = n+1 := by
  have h : ((univ : Finset (Stem n)).filter fun p => sp i p ∈ R).card =
      missingStem R i := by
    have he := sum_indicator (fun p : Stem n => sp i p ∈ R) 1
    rw [mul_one,Fin.sum_univ_castSucc] at he
    rw [← he,missingStem,ordinary,lastCut,sum_indicator,mul_one]
  rw [← h, saved,add_comm,card_filter_add_card_filter_not,card_univ,Fintype.card_fin]

theorem new_count : (terminalUnbought A i).card + (localLeaves A i).card = n+2 := by
  have he : (localLeaves A i).card =
      ((univ : Finset (Tip n)).filter fun t => (i,t) ∈ A).card := by
    symm
    apply card_bij (fun t _ => (i,t))
    · intro t ht
      exact mem_filter.mpr ⟨(mem_filter.mp ht).2,rfl⟩
    · exact fun _ _ _ _ h => congrArg Prod.snd h
    · rintro ⟨a,t⟩ h
      obtain ⟨hx,ha⟩ := mem_filter.mp h
      change a=i at ha
      subst a
      exact ⟨t,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  rw [he,terminalUnbought,add_comm,card_filter_add_card_filter_not,card_univ,tip_size]

namespace Diagram
variable (g : Diagram d b n)
theorem adjacent (hd : 2 ≤ d) (hf : Required g R A) (h : (i,Sum.inl j) ∉ A) :
    sp i j.castSucc ∉ R ∨ sp i j.succ ∉ R := by
  by_contra! he
  obtain ⟨y,hy,hr⟩ := g.distinct_rail (i,.inl j) hd
  have hz := g.invariant (zone_old R i j he.1 he.2) (zone_new A i j h g)
    (hf ⟨_,_,rfl,rfl,hy.symm⟩)
  have hc : zone i j (terminal y) := hz ▸ Or.inl rfl
  rcases hc with h₁ | h₂
  · exact hr (congrArg (fun a : Old d b n => a.1.1) (Option.some.inj (Sum.inl.inj h₁)))
  simp [terminal,node,leafId,sp] at h₂

theorem two_sides (hd : 2 ≤ d) (hf : Required g R A) :
    (ordinaryUnbought A i).card ≤ 2*(saved R i).card := by
  let f := fun j : Fin n => if sp i j.castSucc ∈ R then (true,j.succ) else (false,j.castSucc)
  have h₁ : Set.MapsTo f (ordinaryUnbought A i)
      (↑((univ : Finset Bool) ×ˢ saved R i) : Set (Bool × Stem n)) := by
    intro j hj
    have h := g.adjacent R A i j hd hf (mem_filter.mp hj).2
    unfold f
    split <;> simp [saved] <;> tauto
  have h₂ : Function.Injective f := by
    intro j k h
    unfold f at h
    split_ifs at h <;> simp_all
  simpa using (card_le_card_of_injOn f h₁ h₂.injOn)

theorem special_count (hd : 2 ≤ d) (hf : Required g R A) :
    (terminalUnbought A i).card + (removedSpecial R i).card ≤
      (ordinaryUnbought A i).card + 2 := by
  let Q := (univ : Finset Bool).filter fun a => (i,.inr a) ∉ A
  have hl : (terminalUnbought A i).card = (ordinaryUnbought A i).card + Q.card := by
    have h := sum_indicator (fun t : Tip n => (i,t) ∉ A) 1
    rw [mul_one,Fintype.sum_sum_type,sum_indicator,sum_indicator,mul_one,mul_one] at h
    exact h.symm
  have he : Disjoint Q (removedSpecial R i) := by
    apply disjoint_left.mpr
    intro u hu ht
    exact (mem_filter.mp hu).2 (g.active_sub A
      (g.disconnected_paid R A hd hf (x:=(i,.inr u)) (mem_filter.mp ht).2))
  have hq := card_le_univ (Q ∪ removedSpecial R i)
  rw [card_union_of_disjoint he,Fintype.card_bool] at hq
  omega

theorem all_charged (hd : 2 ≤ d) (hf : Required g R A) :
    (removedTips R i).card ≤ (localLeaves A i).card := by
  apply card_le_card_of_injOn (fun t => (i,t))
  · intro t ht
    exact mem_filter.mpr ⟨g.active_sub A (g.disconnected_paid R A hd hf (mem_filter.mp ht).2),rfl⟩
  · exact fun _ _ _ _ h => congrArg Prod.snd h

end Diagram
end
end Exchange
