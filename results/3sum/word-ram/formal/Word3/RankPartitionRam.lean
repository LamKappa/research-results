import Word3.RankPartitionClear

/-!
A full one-side A-score and partition refinement on the shared RAM.
Space is linear for fixed p. The accumulator argument permits both source
runs to contribute without storing a vector of scores.
-/

namespace Word3.Rank.Partition
open Word3.Ram Finset
variable {A T : Type} [DecidableEq A] [DecidableEq T]
variable {p s w b i j d h l h' l' acc : ℕ} {xs : List A}
variable {f : A → T} {key y : A → ℕ} {m : Store}

def outBase (b p n : ℕ) := b+2*(n*p)
def endAt (b p n : ℕ) := outBase b p n+n

theorem run (I : Store) (r : ℕ) (hs : s ≤ w) (hp : p ≤ w)
    (hi : 22 ≤ i) (hj : 22 ≤ j) (hi' : i+xs.length ≤ b) (hj' : j+xs.length ≤ b)
    (hb : 22 ≤ b) (hspace : endAt b p xs.length ≤ s)
    (hc : acc + xs.length^2 ≤ w) (nd : xs.Nodup)
    (kx : ∀ a ∈ xs, key a < xs.length) (ky : ∀ a ∈ xs, y a < p)
    (xData : data m i xs key) (yData : data m j xs y) (init : Input m b i j xs.length acc)
    (he : Codes xs.toFinset f (joint p key y) (xs.length*p)) :
    ∃ out labels, Run I r s w (program p) m out (price p xs.length) ∧
      out 0 = ↑(acc + aScore xs.toFinset f) ∧ Codes xs.toFinset f labels xs.length ∧
      data out (outBase b p xs.length) xs labels ∧ preserve m out ∧
      ∀ t, 22 ≤ t → (t<b ∨ endAt b p xs.length ≤ t) → out t = m t := by
  let N := xs.length
  let jointKey := joint p key y
  let O := outBase b p N
  have cap : O+N ≤ s := hspace
  have h₀ : b+2*(N*p) ≤ s := le_trans (Nat.le_add_right _ _) cap
  obtain ⟨u,ru,reg,empty,pr,fu⟩ := start_run I r hs hb hp h₀ init
  have x' : data u i xs key := data_move xData (fun t ht ht' => fu t (by omega) (by omega))
  have y' : data u j xs y := data_move yData (fun t ht ht' => fu t (by omega) (by omega))
  have hzero : aScore ∅ jointKey = 0 := by simp [aScore,collisions]
  have reg' : Reg u p b i j N O (acc+aScore ∅ jointKey) := by rw [hzero,Nat.add_zero];exact reg
  have rep : Reps ((∅ : Finset A).image jointKey) (fun _ => 0) N N :=
    ⟨fun _ h => by simp at h,fun _ h => by simp at h⟩
  have htab : stored u b (N*p) ∅ jointKey (fun _ => 0) := by
    intro t ht
    exact ⟨by simpa [freq,fiber] using empty t ht,fun h => by simp at h⟩
  obtain ⟨out,R,rr,hout,good,_,rows,_,pres,high⟩ :=
    sweep I r hs hi hj hi' hj' hb le_rfl cap (by simp [N]) (by omega) hc
      (by simp) nd kx ky x' y' reg' htab rep
  rw [empty_union] at good hout
  refine ⟨out,R ∘ jointKey,?_,?_,he.trans good.codes,rows,pr.trans pres,?_⟩
  · rw [price,Nat.mul_comm 54,Nat.mul_comm 329, show xs.length*p*54 + xs.length*329 + 126 =
        xs.length*p*54+122+(xs.length*329+3)+1 by omega]
    exact .seq ru rr
  · rw [← he.aScore_eq]
    exact hout
  intro t ht h
  have hh : t < b ∨ O + N ≤ t := h
  have hh' : t < b ∨ b + 2*(N*p) ≤ t := by unfold O outBase at hh;omega
  exact (high _ ht (hh.imp_right Or.inr)).trans (fu _ ht hh')

variable [Fact p.Prime]

theorem candidate (I : Store) (r : ℕ) (hs : s ≤ w) (hp : p ≤ w)
    (hi : 22 ≤ i) (hj : 22 ≤ j) (hi' : i+xs.length ≤ b) (hj' : j+xs.length ≤ b)
    (hb : 22 ≤ b) (hspace : endAt b p xs.length ≤ s)
    (hc : acc + xs.length^2 ≤ w) (nd : xs.Nodup)
    {x : A → Dig p d} {P : Plan p d h l} {Q : Plan p d h' l'} {row : Row p d}
    (href : P.Refines Q row) (hk : Codes xs.toFinset (P.full ∘ x) key xs.length)
    (xData : data m i xs key) (yData : data m j xs (fun a => (row (x a)).val))
    (init : Input m b i j xs.length acc) :
    ∃ out labels, Run I r s w (program p) m out (price p xs.length) ∧
      out 0 = ↑(acc + aScore xs.toFinset (Q.full ∘ x)) ∧
      Codes xs.toFinset (Q.full ∘ x) labels xs.length ∧
      (∀ k, bScore xs.toFinset x labels k = bScore xs.toFinset x (Q.full ∘ x) k) ∧
      data out (outBase b p xs.length) xs labels ∧ preserve m out ∧
      ∀ t, 22 ≤ t → (t<b ∨ endAt b p xs.length ≤ t) → out t = m t := by
  have ext := hk.extend x row
  have he : Codes xs.toFinset (Q.full ∘ x)
      (joint p key (fun a => (row (x a)).val)) (xs.length*p) :=
    ⟨ext.bound,fun a ha a' ha' => (ext.exact _ ha _ ha').trans (Data.same_tag href x a a').symm⟩
  obtain ⟨out,labels,hr,hscore,hl,hd,hp',hframe⟩ :=
    run I r hs hp hi hj hi' hj' hb hspace hc nd
      (fun a h => hk.bound a (List.mem_toFinset.mpr h)) (fun _ _ => ZMod.val_lt _)
      xData yData init he
  exact ⟨out,labels,hr,hscore,hl,hl.bScore_eq x,hd,hp',hframe⟩

end Word3.Rank.Partition
