import Word3.RankChoice

/-! Execution of individual high, D and tail rows. The same accepted
ordinal determines the score cache, compact ID map, packed label and
all writes in the follow-up installation pass. -/

namespace Word3.Rank.Deploy.Job
open Word3.Ram Partition ScanRam FieldRam
variable {E : Type} {p k a b c s w r y z budget : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {m u v I source : Store} {B C : Evaluation}

structure Widths (J : Job p k) (s w budget : ℕ) : Prop extends J.Amount s w where
  gates : GateRam.limit p J.n J.dim k budget ≤ w

theorem Widths.limits (h : J.Widths s w budget) (valid : J.Valid) :
    Limits p J.dim J.n k budget s w := by
  have reg := h.toFits.regions valid
  have ord := reg.order
  exact ⟨by omega,h.width,count_bound reg,h.gates⟩

structure Last (J : Job p k) (source I : Store) (r s w : ℕ) (b c : ℕ)
    (P : Plan p J.dim a (b+c)) (f : ℕ) (C : Evaluation) (R : Checks J.Idx) (z : ℕ) :
    Prop where
  computed : J.Implements source I r s w b c P f C R.third R.Reached
  bound : ∀ j < J.H, R.Reached (J.ordinal j) → C.price j ≤ z

def priceB (J : Job p k) := (second p k J.n J.dim).price 0

def rowTime (J : Job p k) (y z : ℕ) := J.searchTicks y z + installTicks p J.n + 1

def highRow (p k : ℕ) [Fact p.Prime] (C : Code) :=
  Code.seq (.seq (block (kickoff k)) (highCode p k (collisionCode p)
    (BinData.bucketCodeAll p k) C)) (install p k 0)

def middleRow (p k : ℕ) [Fact p.Prime] (C : Code) :=
  Code.seq (.seq (block (kickoff k)) (middleCode p k (collisionCode p)
    (BinData.bucketCodeAll p k) C)) (install p k 1)

def tailRow (p k : ℕ) (B C : Code) :=
  Code.seq (.seq (block (kickoff k)) (tailCode p k (collisionCode p) B C)) (install p k 2)

theorem handover {f : ℕ} (reg : J.Regions s w) (old : J.locked m u)
    (next : J.control u v) (phase : m (header k+12) = f) :
    J.unchanged m v ∧ v (header k+12) = f := by
  have hx := old.control reg
  exact ⟨hx.1.trans next.1,(next.2.2 _ (Or.inl rfl)).trans
    ((hx.2 _ (Or.inl rfl)).trans phase)⟩

theorem high_row {P : Plan p J.dim a 0} (valid : J.Valid)
    (fit : J.Widths s w budget) (hn : a < J.h)
    (prior : J.unchanged source m) (state : J.State 0 0 P m) (phase : m (header k+12) = ↑(0:ℕ))
    (cache : J.CachedB P m) (hm : Word3.Ram.Fits w m)
    (last : J.Last source I r s w 0 0 P 0 C (J.D.highChecks P k) z) :
    ∃ out t, Run I r s w (highRow p k C.code) m out t ∧ t ≤ J.rowTime J.priceB z ∧
      J.unchanged m out ∧ out (header k+12) = ↑(0:ℕ) ∧
      J.State 0 0 (J.D.highNext P k) out ∧ J.CachedB (J.D.highNext P k) out := by
  have full := fit.toAmount
  have reg := fit.toFits.regions valid
  let R := J.D.highChecks P k
  let Q := fun i => P.highStep (J.menuRow i)
  have evB := bucket_impl (source := source) (I := I) (r := r) (P := P) (b := 0) (c := 0) (f := 0)
    valid full R.second R.first.Pass Q (fun _ => P.highStep_refines _) (fun _ => rfl)
  have price : J.Pay R (second p k J.n J.dim) C J.priceB z :=
    ⟨fun _ _ _ => le_rfl,last.bound⟩
  obtain ⟨u,t,j,ru,cu,h⟩ := search_run (R := R) prior valid full state phase hm cache
    (Data.high_sound P valid.project valid.rank)
    (high_space (fit.limits valid) valid.sizes P _) Q (fun _ => P.highStep_refines _)
    (fun _ => rfl) evB last.computed price
  obtain ⟨v,t',rv,cv,state',keep⟩ := extend_high I r valid full
    (h.memory.state valid reg state) h.position h.bound hn
  have frame := handover reg h.memory keep phase
  rw [h.row] at state'
  obtain ⟨h1,h2,h3⟩ := h.scores
  rw [h.chosen] at h1 h2 h3
  exact ⟨_,_,.seq ru rv,Nat.add_le_add_right (Nat.add_le_add cu cv) _,
    frame.1,frame.2,state',
    (keep.2.1 11 (by decide) (by decide)).trans h1,
    (keep.2.1 12 (by decide) (by decide)).trans h2,
    (keep.2.1 13 (by decide) (by decide)).trans h3⟩

theorem middle_row {P : Plan p J.dim J.h b} (valid : J.Valid)
    (fit : J.Widths s w budget) (hn : b < J.l)
    (prior : J.unchanged source m) (state : J.State b 0 P m) (phase : m (header k+12) = ↑(1:ℕ))
    (cache : J.CachedB P m) (hm : Word3.Ram.Fits w m)
    (last : J.Last source I r s w b 0 P 1 C (J.D.middleChecks P k) z) :
    ∃ out t, Run I r s w (middleRow p k C.code) m out t ∧ t ≤ J.rowTime J.priceB z ∧
      J.unchanged m out ∧ out (header k+12) = ↑(1:ℕ) ∧
      J.State (b+1) 0 (J.D.middleNext P k) out ∧ J.CachedB (J.D.middleNext P k) out := by
  have full := fit.toAmount
  have reg := fit.toFits.regions valid
  let R := J.D.middleChecks P k
  let Q := fun i => P.lowStep (J.menuRow i)
  have evB := bucket_impl (source := source) (I := I) (r := r) (P := P) (b := b) (c := 0) (f := 1)
    valid full R.second R.first.Pass Q (fun _ => P.lowStep_refines _) (fun _ => rfl)
  have price : J.Pay R (second p k J.n J.dim) C J.priceB z :=
    ⟨fun _ _ _ => le_rfl,last.bound⟩
  obtain ⟨u,t,j,ru,cu,h⟩ := search_run (R := R) prior valid full state phase hm cache
    (Data.middle_sound P valid.project valid.rank)
    (middle_space (fit.limits valid) valid.sizes P _) Q (fun _ => P.lowStep_refines _)
    (fun _ => rfl) evB last.computed price
  obtain ⟨v,t',rv,cv,state',keep⟩ := extend_middle I r valid full
    (h.memory.state valid reg state) h.position h.bound hn
  have frame := handover reg h.memory keep phase
  rw [h.row] at state'
  obtain ⟨h1,h2,h3⟩ := h.scores
  rw [h.chosen] at h1 h2 h3
  exact ⟨_,_,.seq ru rv,Nat.add_le_add_right (Nat.add_le_add cu cv) _,
    frame.1,frame.2,state',
    (keep.2.1 11 (by decide) (by decide)).trans h1,
    (keep.2.1 12 (by decide) (by decide)).trans h2,
    (keep.2.1 13 (by decide) (by decide)).trans h3⟩

end Word3.Rank.Deploy.Job
