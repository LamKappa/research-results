import EF.Criterion
import EF.Binary

noncomputable section
namespace OBP.EF.Batch

/-- FF always prefers the older bin. Best-Fit prefers the newer bin only
when its load is strictly larger, breaking ties by opening order. -/
def ff : Pref := fun _ _ _ => False
def bf : Pref := fun _ a b => b.sum < a.sum

theorem ff_rule : Obeys firstFit (select ff) := by
  intro x xs hv
  have m := firstFit_isFF _ _ hv
  generalize firstFit.run xs = l at m ⊢
  generalize firstFit.run (x::xs) = r at m ⊢
  cases m with
  | fresh l hn => exact .fresh _ hn
  | reuse p b q hc hn =>
    exact .reuse p b q hc ⟨fun _ _ _ hf => hf,fun c h cc => (hn c h cc).elim⟩

theorem ff_passes : Test ff :=
  (criterion_abs ff_rule).mpr (ff_upper firstFit firstFit_isFF)

theorem bf_possible : Possible (select bf) := by
  classical
  intro x l
  by_cases h : ∃ b ∈ l, Can b x
  · let F := l.toFinset.filter (fun b => Can b x)
    have mem (b : Bin) : b ∈ F ↔ b ∈ l ∧ Can b x := by simp [F]
    obtain ⟨b,hb,hc⟩ := h
    obtain ⟨a,ha,hm⟩ := F.exists_max_image vol ⟨b,(mem b).mpr ⟨hb,hc⟩⟩
    obtain ⟨ma,ca⟩ := (mem a).mp ha
    obtain ⟨p,d,q,e,⟨hd,eq⟩,older⟩ := (Binary.select (fun b => Can b x ∧ vol b = vol a)
      l ⟨a,ma,ca,rfl⟩).1
    rw [e]
    refine ⟨_,.reuse p d q hd ⟨?_,?_⟩⟩
    · intro c mc cc
      have hca := hm c ((mem c).mpr ⟨by rw [e];simp [mc],cc⟩)
      exact not_lt.mpr (hca.trans eq.ge)
    intro c mc cc
    have hca := hm c ((mem c).mpr ⟨by rw [e];simp [mc],cc⟩)
    exact (lt_of_le_of_ne hca (fun h' => older c mc ⟨cc,h'⟩)).trans_le eq.ge
  exact ⟨_,.fresh l (fun b hb hc => h ⟨b,hb,hc⟩)⟩

theorem bf_fails : ¬Test bf := by
  let y : ℝ := 5/1000
  let a : ℝ := 500/1000
  let b : ℝ := 510/1000
  let c : ℝ := 520/1000
  have s1 : Plain bf [{a}] := .fresh .nil (by norm_num [a]) (by norm_num [a]) (by simp)
  have s2 := Plain.reuse (p:=[]) (q:=[]) (b:={a}) (s:=y) s1 (by norm_num [y])
    (by norm_num [y]) (by norm_num [a,y]) (by simp) (by simp)
  have s3 := Plain.fresh (s:=b) s2 (by norm_num [b]) (by norm_num [b])
    (by norm_num [a,b,y])
  have s4 := Plain.reuse (p:=[]) (q:=[y ::ₘ ({a} : Bag)]) (b:={b}) (s:=y) s3
    (by norm_num [y]) (by norm_num [y]) (by norm_num [y,b])
    (by simp) (by norm_num [a,b,y,bf])
  have s5 := Plain.fresh (s:=c) s4 (by norm_num [c]) (by norm_num [c])
    (by norm_num [a,b,c,y])
  have s6 := Plain.reuse (p:=[]) (q:=[y ::ₘ ({b} : Bag),y ::ₘ {a}]) (b:={c}) (s:=y) s5
    (by norm_num [y]) (by norm_num [y]) (by norm_num [y,c])
    (by simp) (by norm_num [a,b,c,y,bf])
  intro test
  have hz := test _ _ _ s6 (.cons (.cons (.cons .nil))) (by norm_num [y])
  norm_num [a,b,c,y] at hz

end OBP.EF.Batch
