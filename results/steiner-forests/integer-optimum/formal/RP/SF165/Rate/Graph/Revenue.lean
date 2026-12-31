import RP.SF165.Rate.Graph.Duplex

/-! Realize the common weighted extension in both regimes. Arbitrary
requests may be proxies. We only require the actual binary projection
to agree with a real representative modulo the protected subspace. -/
namespace R65.Rate.Graph
open R67 R67.Guard Finset Submodule
noncomputable section
open scoped Classical
variable {V X E D I : Type} [DecidableEq X] [DecidableEq D] [Fintype D] [DecidableEq E]
  {F A P : Finset E} {s : E → Mask D} {R : Finset D} {r : E}
  {G : Ends X ↥A} {h : ↥A} {g : Net V E D}
  {B : Finset (Mask D)} {D₀ : Finset I} {u : I → Mask D} {w : I → ℚ} {m : I → ℕ}

def Collected (g : Net V E D) (P F : Finset E) (s : E → Mask D) (R : Finset D)
    (A : Finset E) (h : ↥A) (B : Finset (Mask D))
    (D₀ : Finset I) (u : I → Mask D) (w : I → ℚ) (m : I → ℕ) :=
  ∃ S ⊆ D₀,∃ q,Duplex g P F s R A h (baseSpace R B) (combined B S u) ∅ q ∧
    ∑ i ∈ D₀,w i*m i ≤ 4*∑ i ∈ S,w i

theorem View.collect (a : View F s R r A G h) (hr : g.Routing P F s)
    (hb : Base (labels R s A) R h B)
    (hq : faithful (clip R) (rows id (combined B D₀ u)))
    (hg : Claimable (labels R s A) (whole (labels R s A) h) (baseSpace R B) D₀
      (clip R ∘ u) w m) :
    Collected g P F s R A h B D₀ u w m := by
  obtain ⟨S,hs,T,ht,hm,hg'⟩ := hg
  obtain ⟨q,hp⟩ := a.extend hr hb hq hs ht hm
  exact ⟨S,hs,q,hp,hg'⟩

theorem View.ordinary (a : View F s R r A G h) (hr : g.Routing P F s)
    (hb : Base (labels R s A) R h B)
    (hq : faithful (clip R) (rows id (combined B D₀ u))) (hw : ∀ i ∈ D₀,0 ≤ w i)
    (ha : ∀ i ∈ D₀,∃ e,labels R s A e ∉ whole (labels R s A) h ∧
      (baseSpace R B).mkQ (clip R (u i))=(baseSpace R B).mkQ (labels R s A e) ∧ m i ≤ 1) :
    Collected g P F s R A h B D₀ u w m :=
  a.collect hr hb hq (ordinary_claim a.code h hw ha)

theorem View.joint [Fintype X] (a : View F s R r A G h) (hr : g.Routing P F s)
    (hb : Base (labels R s A) R h B)
    (hq : faithful (clip R) (rows id (combined B D₀ u))) (hw : ∀ i ∈ D₀,0 ≤ w i)
    (p : Selection G h) (hp : ∀ Z : Zone G h,Z.Order (p Z))
    (ha : ∀ i ∈ D₀,∃ e,(labels R s A e ∉ whole (labels R s A) h ∧
      Admissible G h (labels R s A) (baseSpace R B) p e) ∧
      (baseSpace R B).mkQ (clip R (u i))=(baseSpace R B).mkQ (labels R s A e) ∧
      m i ≤ shares G h e) :
    Collected g P F s R A h B D₀ u w m :=
  a.collect hr hb hq (combined_claim a.code h hw hb.root p hp ha)

variable {L : Finset (Mask D)} {price : Mask D → ℚ} {share : Mask D → ℕ}

def PaidWords (g : Net V E D) (P F : Finset E) (s : E → Mask D) (R : Finset D)
    (A : Finset E) (h : ↥A) (B L : Finset (Mask D)) (price : Mask D → ℚ)
    (share : Mask D → ℕ) :=
  ∃ S ⊆ L,∃ q,Duplex g P F s R A h (baseSpace R B) (B ∪ S) ∅ q ∧
    (∑ i ∈ B,price i) + (∑ i ∈ L,price i*share i)/4 ≤ ∑ i ∈ B ∪ S,price i

theorem Collected.words (hc : Collected g P F s R A h B L id price share)
    (hd : Disjoint B L) : PaidWords g P F s R A h B L price share := by
  obtain ⟨S,hs,q,hq,hc'⟩ := hc
  rw [combined,image_id] at hq
  refine ⟨S,hs,q,hq,?_⟩
  rw [sum_union (hd.mono_right hs)]
  linarith only [hc']

theorem View.ordinary_words (a : View F s R r A G h) (hr : g.Routing P F s)
    (hb : Base (labels R s A) R h B)
    (hq : faithful (clip R) (rows id (B ∪ L))) (hd : Disjoint B L)
    (hw : ∀ i ∈ L,0 ≤ price i)
    (ha : ∀ i ∈ L,∃ e,labels R s A e ∉ whole (labels R s A) h ∧
      (baseSpace R B).mkQ (clip R i)=(baseSpace R B).mkQ (labels R s A e) ∧ share i ≤ 1) :
    PaidWords g P F s R A h B L price share :=
  (a.ordinary hr hb (u:=id) (by rw [combined,image_id];exact hq) hw ha).words hd

theorem View.joint_words [Fintype X] (a : View F s R r A G h) (hr : g.Routing P F s)
    (hb : Base (labels R s A) R h B)
    (hq : faithful (clip R) (rows id (B ∪ L))) (hd : Disjoint B L)
    (hw : ∀ i ∈ L,0 ≤ price i)
    (p : Selection G h) (hp : ∀ Z : Zone G h,Z.Order (p Z))
    (ha : ∀ i ∈ L,∃ e,(labels R s A e ∉ whole (labels R s A) h ∧
      Admissible G h (labels R s A) (baseSpace R B) p e) ∧
      (baseSpace R B).mkQ (clip R i)=(baseSpace R B).mkQ (labels R s A e) ∧
      share i ≤ shares G h e) :
    PaidWords g P F s R A h B L price share :=
  (a.joint hr hb (u:=id) (by rw [combined,image_id];exact hq) hw p hp ha).words hd

end
end R65.Rate.Graph
