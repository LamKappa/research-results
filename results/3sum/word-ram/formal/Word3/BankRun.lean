import Word3.Scratch

/-! Per-bank construction with its exact memory frame. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Setup
open Ram Source Trie Trie.Model Probe.Axes Rank.Deploy
variable {κ p m k n w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
variable {N : Prepare.Data T w → ℕ}
  {v f : (x : Prepare.Data T w) → Fin (N x) → ℤ}
  {K : Prepare.Data T w → ℕ → ℕ} {V F : Prepare.Data T w → ℕ → ℤ}
  {i : ℕ}

def Has (i : ℕ) (N : Prepare.Data T w → ℕ) (F : Prepare.Data T w → ℕ → ℤ)
    (x : Prepare.Data T w) (m : Store) :=
  Present (table i x) (digits x) (1+N x*digits x) (F x) m

def Built (i : ℕ) (N : Prepare.Data T w → ℕ) (F : Prepare.Data T w → ℕ → ℤ) :=
  ArrayRun.Run (source T w) Prepare.Data.n (bank i) (bank (i+1)) (Has i N F)

theorem in_room (i : ℕ) (hi : i < 7) {x : Prepare.Data T w} {D u} (h : Ports x D u) :
    bank (i+1) x ≤ D.words :=
  (monotone x hi).trans ((bank_le x).trans ((ranks_le x).trans ((coeff_le x).trans h.space)))

theorem wiring (hi : i < 7) (hn : NatFast (source T w) N) (hN : ∀ x, N x ≤ x.n) :
    Model.Setup (source T w) (table i) digits (bank i) N := by
  refine ⟨small T w,table_read _ _ _,depth_read κ (raw T w).size,bank_read _ _ _,hn,
    ⟨?_,?_⟩,?_,?_,?_⟩
  · intro x D m h
    have upper := (tape_le x i).trans (in_room _ hi h)
    unfold table at upper
    exact ⟨bank_low x _,(Nat.add_le_add_left (Nat.mul_le_mul_left _ (hN x)) _).trans upper⟩
  · intro x D m u h e
    have hl := (front_le x).trans (bank_low x i)
    exact ⟨h.tape,h.length,h.space,(e _ (.inl (show 17 < bank i x by omega))).trans h.arg⟩
  · exact fun x => (Nat.le_succ _).trans ((front_le x).trans (bank_low x i))
  · exact fun x => Nat.add_le_add_left (Nat.mul_le_mul_left _ (hN x)) _
  · exact fun h => (span_le _ _ (hN _)).trans (in_room i hi h)

theorem persistent (i : ℕ) (F : Prepare.Data T w → ℕ → ℤ) (hN : ∀ x, N x ≤ x.n) :
    ArrayRun.Stable (bank i) (bank (i+1)) (Has i N F) := by
  intro x m u t e
  apply Present.move t
  intro j hj hk
  exact e j ((Nat.le_add_right _ _).trans hj) (hk.trans_le (span_le x i (hN x)))

theorem build {mode : Bool} {j : ℕ} (hi : i < 7) (hn : NatFast (source T w) N)
    (hN : ∀ x, N x ≤ x.n) (a : Model.Data (source T w) mode digits N K V j) :
    Built i N (fun x => actual mode (N x) (K x) (V x)) := by
  apply Does.imp (Does.widen (build_table (wiring hi hn hN) a) hN)
  intro x dev m u h g
  have hl := (front_le x).trans (bank_low x i)
  have keep := g.same 17 le_rfl (.inl (by decide : 17 < 18)) (.inl (by omega))
  refine ⟨⟨h.tape,h.length,h.space,keep.trans h.arg⟩,?_,g.table⟩
  intro z hz e range
  exact g.same z hz e (range.imp_right fun h => (span_le x i (hN x)).trans h)

theorem index (hi : i < 7) (u : Column (source T w) κ v) :
    Built i N (indexValue (source T w) κ v) :=
  build hi u.count u.short u.primary

theorem sums (hi : i < 7) (u : Column (source T w) κ v)
    (work : Fill.Local (source T w) N f) (h : ℕ)
    (bound : ∀ x i, (f x i).natAbs ≤ (x.n+2)^h) :
    Built i N (sumValue (source T w) κ v f) :=
  build hi u.count u.short (u.sums work h bound)

end Word3.Setup
