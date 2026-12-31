import RP.SF167.Exposure
/-! Only the scalar weight of odd active cuts has to be carried across the
last step. It can be evaluated from ordinary histories and one mask. -/
namespace R67.Net
noncomputable section
open Finset
variable {V E D : Type} [DecidableEq E] [Fintype D] (g : Net V E D)
variable {P P' Q : Finset E} {a : Mask D}

omit [DecidableEq E] in
theorem join_capacity (h : g.realizes P Q a) (l : V → Bit) (hl : g.closed P l) :
    oddVal (g.sig l) a ≤ ∑ i ∈ Q, g.cap l i := by
  by_cases hc : g.closed Q l
  · simp only [oddVal,g.mask_orthogonal h hl hc,oneBit]
    exact sum_nonneg fun i _ => g.cap_nn _ _
  · apply le_trans _ (g.cap_one hc)
    unfold oddVal oneBit
    split <;> norm_num

omit [DecidableEq E] in
theorem join_prefix (h : g.realizes P Q a) (hsub : P ⊆ P') : g.realizes P' Q a := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,fun l hl => hr l (fun i hi => hl _ (hsub hi))⟩

variable [DecidableEq V] [Fintype V]
def signal : History E → Finset E → Mask D → ℚ
  | .done, _, _ => 0
  | .tick e t h, P, b =>
    t * (∑ S ∈ g.active P, oddVal (g.sig (tag S)) b) + signal h (insert e P) b

theorem signal_le {w : E → ℚ} {h : History E} (hh : g.Progress P w h)
    (hw : ∀ i, 0 ≤ w i) (hc : g.realizes P Q a) :
    g.signal h P a ≤ ∑ i ∈ Q, w i := by
  induction hh with
  | done _ =>
    rw [signal]
    exact sum_nonneg fun i _ => hw i
  | @tick P w e t h _ _ ht _ hsafe _ ih =>
    rw [signal]
    have h0 := ih hsafe (g.join_prefix hc (subset_insert _ _))
    have hl := sum_le_sum (s:=g.active P)
      (fun S hs => g.join_capacity hc _ (g.active_closed hs))
    rw [sum_comm] at hl
    rw [g.bill_split P Q w t]
    exact add_le_add (mul_le_mul_of_nonneg_left hl ht) h0 |>.trans_eq (add_comm _ _)

theorem signal_half [DecidableEq D] (h : History E) (P : Finset E) :
    (fair D).avg (g.signal h P) = g.volume h P / 2 := by
  induction h generalizing P with
  | done => simpa [signal,volume] using (fair D).const 0
  | tick e t h ih =>
    change (fair D).avg (fun x => t * (∑ S ∈ g.active P, oddVal (g.sig (tag S)) x) +
      g.signal h (insert e P) x) = _
    rw [Mass.add,Mass.scale,Mass.sums,ih,volume]
    have h' : ∑ S ∈ g.active P, (fair D).avg (oddVal (g.sig (tag S))) =
        (g.active P).card • (1/2:ℚ) :=
      sum_eq_card_nsmul fun _ hs => fair_row (g.active_need hs)
    rw [h',nsmul_eq_mul]
    ring

omit [Fintype D] [DecidableEq V] in
theorem partition_blocks (hp : g.partitionEq P P') : g.block P = g.block P' := by
  funext x
  ext y
  rw [in_block,in_block,hp y x]

omit [Fintype D] in
theorem active_same (hp : g.partitionEq P P') : g.active P = g.active P' := by
  simp only [active,parts,g.partition_blocks hp]

omit [Fintype D] [DecidableEq V] [Fintype V] in
theorem insert_same (hp : g.partitionEq P P') (e : E) :
    g.partitionEq (insert e P) (insert e P') := by
  simpa [union_comm] using g.partition_add hp {e}

omit [Fintype D] in
theorem growth_same (hp : g.partitionEq P P') (es : List E) (n : ℕ) (w : E → ℚ) :
    g.growth es n P w = g.growth es n P' w := by
  induction n generalizing P P' w with
  | zero => rfl
  | succ n ih =>
    have he : g.serves P = g.serves P' := propext <| forall_congr' fun _ => hp _ _
    have hc : g.candidates es P w = g.candidates es P' w := by
      have hn : g.eligible P w = g.eligible P' w := by
        funext i
        simp only [eligible,hp _ _,load,g.active_same hp]
      unfold candidates
      apply congrArg (fun f => es.filter f)
      funext i
      by_cases hi : g.eligible P w i
      · have hi' : g.eligible P' w i := by rw [← hn]; exact hi
        simp [hi,hi']
      · have hi' : ¬g.eligible P' w i := by rw [← hn]; exact hi
        simp [hi,hi']
    have ht : g.timeTo P w = g.timeTo P' w := by
      funext i
      simp only [timeTo,load,g.active_same hp]
    have hs : g.chooseEdge es P w = g.chooseEdge es P' w := by
      rw [chooseEdge,chooseEdge,hc,ht]
    rw [growth,growth]
    by_cases h0 : g.serves P
    · rw [ite_eq_left h0,ite_eq_left (show g.serves P' by rwa [← he])]
    rw [ite_eq_right h0,ite_eq_right (show ¬g.serves P' by rwa [← he]),hs,ht]
    cases g.chooseEdge es P' w with
    | none => rfl
    | some e =>
      have hu : g.updated P w = g.updated P' w := by
        funext t i
        simp only [updated,load,g.active_same hp]
      simp only [hu,ih (g.insert_same hp e)]

theorem signal_same (hp : g.partitionEq P P') (h : History E) :
    g.signal h P = g.signal h P' := by
  induction h generalizing P P' with
  | done => rfl
  | tick e t h ih =>
    funext b
    rw [signal,signal,g.active_same hp,ih (g.insert_same hp e)]

variable [Fintype E]
def exposed (es : List E) (a : Mask D) (P : Finset E) :=
  g.signal (g.ordinary es P) P a

theorem exposed_same (hp : g.partitionEq P P') (es : List E) (a : Mask D) :
    g.exposed es a P = g.exposed es a P' := by
  unfold exposed ordinary
  rw [g.growth_same hp,g.signal_same hp]

theorem exposed_le (hg : g.possible) (es : List E) (hall : ∀ e, e ∈ es)
    (h : g.realizes ∅ Q a) (P : Finset E) :
    g.exposed es a P ≤ g.bill (Q \ P) :=
  g.signal_le (g.ordinary_spec hg es hall P) g.nn (g.from_empty h P)

end
end R67.Net
