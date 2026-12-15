import Evidence.Store

namespace Evidence.Band
open RealT4 RealT4.AP RealT4.Machine
noncomputable section

variable {s D u : ℕ} {X : List Left} {Y : List Right} {Q : List Ask}
variable {M : Matrix} {F : Wide}

theorem below {i : ℕ} (hi : i ≤ lim u) : i < 2^depth u :=
  (hi.trans (fits_lim u)).trans_lt (layout u).full

theorem route_le (G : Group u s D X Y Q) {i : ℕ} (hi : i ≤ lim u) :
    route u s D Q i ≤ s := by
  rw [rank_get G.ok hi]
  split
  next h => exact (List.idxOf_lt_length_iff.mpr h).le.trans ((names_size Q G.pos).trans G.cap)
  · exact le_rfl

theorem three_ok (G : Group u s D X Y Q) (hs : s ≤ 2^(u+2))
    (hl : Linear s M F) (k : ℕ) {i : ℕ} (hi : i<s) :
    Tree.fetch (depth u) i
      (three (depth u) D (route u s D Q) (firstPass F s D k) X Y (jobs D Q)) 0 =
    byRow X (route u s D Q) (byKey Y (column s D k (route u s D Q) M (jobs D Q))) i := by
  have hsmall : s < 2^depth u := hs.trans_lt
    (Nat.pow_lt_pow_right (by decide) (by unfold depth; omega))
  unfold three byRow
  rw [read_emit _ _ _ (fun x hx => (route_le G (G.ok.xf _ hx).1).trans_lt hsmall) (hi.trans hsmall)]
  apply total_congr; intro x hx
  split
  · rw [read_emit _ _ _ (fun y hy => below (G.ok.yf _ hy).1) (below (G.ok.xf _ hx).2.1)]
    apply total_congr; intro y hy
    split
    · rw [read_emit (jobs D Q) _ _ (fun z hz => below (G.ok.tag_ok (List.mem_filter.mp hz).1).2.1)
        (below (G.ok.yf _ hy).2.1)]
      apply total_congr; intro z hz
      obtain ⟨_,hv,hr⟩ := active G hz
      rw [first_ok hl hr hv k]
    · rfl
  · rfl

def fillRegister (F : Wide) (h s D k : ℕ) (r : ℕ → ℕ)
    (X : List Left) (Y : List Right) (Z : List Query) :=
  let a := firstPass F s D k
  let t := three h D r a X Y Z
  let v := table s (fun i => Tree.fetch h i t 0)
  let z := table s (F (fun i => atD v i 0))
  Register.horner (k*D) (fun i => atD z i 0) s

theorem same_on (hl : Linear s M F) {a b : ℕ → ℤ}
    (h : ∀ i < s, a i=b i) {i : ℕ} (hi : i<s) : F a i = F b i := by
  rw [hl a i hi,hl b i hi]
  exact Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_range.mp hj)]

theorem filled (G : Group u s D X Y Q) (hs : s ≤ 2^(u+2))
    (hl : Linear s M F) (k : ℕ) :
    (fillRegister F (depth u) s D k (route u s D Q) X Y (jobs D Q) : ℝ) =
      Lane.atScale k (2*s*D) (digit s D (route u s D Q) M X Y (jobs D Q)) := by
  let c := digit s D (route u s D Q) M X Y (jobs D Q)
  have hc : ((weigh (2*s*D) (fun e => (2:ℤ)^(k*e)) c : ℤ) : ℝ) = Lane.atScale k (2*s*D) c := by
    rw [← weigh_real]
    simp [weigh,Int.cast_sum]
  change _ = Lane.atScale _ _ c
  rw [← hc]
  apply congrArg Int.cast
  unfold c
  rw [← pack_eq hl D k _ _ _ _ (fun z hz => (active G hz).2.1)]
  unfold fillRegister
  rw [Register.horner_eq,Register.horner_eq]
  apply Finset.sum_congr rfl; intro i hi
  have h := Finset.mem_range.mp hi
  rw [table_get h]
  apply congrArg (_ * ·)
  apply same_on hl _ h
  intro j hj
  rw [table_get hj,three_ok G hs hl k hj]

end
end Evidence.Band
