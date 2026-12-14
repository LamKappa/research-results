import EF.Rule

namespace OBP.EF

theorem Before.refl (b : Bin) : Before b b := fun y hy => ⟨y,hy,le_rfl⟩

theorem Before.trans {b c e : Bin} (h : Before b c) (g : Before c e) : Before b e := by
  intro y hy
  obtain ⟨x,hx,hxy⟩ := g y hy
  obtain ⟨z,hz,hzx⟩ := h x hx
  exact ⟨z,hz,hzx.trans hxy⟩

theorem Before.total (b c : Bin) : Before b c ∨ Before c b := by
  by_cases h : Before b c
  · exact .inl h
  unfold Before at h
  push Not at h
  obtain ⟨y,hy,hm⟩ := h
  exact .inr (fun x hx => ⟨y,hy,(hm x hx).le⟩)

theorem best (x : Item) (l : List Bin) (h : ∃ b ∈ l, Can b x) :
    ∃ b ∈ l, Can b x ∧ ∀ c ∈ l, Can c x → Before b c := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases g : ∃ b ∈ l, Can b x
    · obtain ⟨b,hb,hc,hu⟩ := ih g
      by_cases ha : Can a x
      · rcases Before.total a b with e|e
        · refine ⟨a,by simp,ha,?_⟩
          rw [List.forall_mem_cons]
          exact ⟨fun _ => Before.refl _,fun c hm hn => e.trans (hu c hm hn)⟩
        exact ⟨b,by simp [hb],hc,List.forall_mem_cons.mpr ⟨fun _ => e,hu⟩⟩
      exact ⟨b,by simp [hb],hc,List.forall_mem_cons.mpr ⟨fun h' => (ha h').elim,hu⟩⟩
    obtain ⟨b,hb,hc⟩ := h
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨b,by simp,hc,List.forall_mem_cons.mpr
        ⟨fun _ => Before.refl _,fun c hm hn => (g ⟨c,hm,hn⟩).elim⟩⟩
    exact (g ⟨b,hb,hc⟩).elim

theorem exists_move (x : Item) (l : List Bin) : ∃ r, Move x l r := by
  by_cases h : ∃ b ∈ l, Can b x
  · obtain ⟨b,hb,hc,hk⟩ := best x l h
    obtain ⟨p,q,rfl⟩ := List.append_of_mem hb
    exact ⟨_,.reuse p b q hc hk⟩
  exact ⟨_,.fresh l (fun b hb hc => h ⟨b,hb,hc⟩)⟩

noncomputable def run : List Item → List Bin
  | [] => []
  | x :: xs => Classical.choose (exists_move x (run xs))

theorem run_move (x : Item) (xs : List Item) : Move x (run xs) (run (x::xs)) := by
  rw [run]; exact Classical.choose_spec (exists_move x (run xs))

noncomputable def algorithm : Online where
  run := run
  nil := rfl
  step x xs _ := by
    have h := run_move x xs
    generalize run xs = a at h ⊢
    generalize run (x::xs) = b at h ⊢
    cases h with
    | fresh => exact .fresh _
    | reuse p b q hc _ => exact .reuse p b q hc

theorem isEF : IsEF algorithm := fun x xs _ => run_move x xs
end OBP.EF
