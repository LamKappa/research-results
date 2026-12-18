import RP.Tempo.SyncCalc


/-! Access -/
namespace Tempo.Joint
open Finset QCode Tickets
def CanCall {I : Type} (m : I → Scale) (x : I → Word) {A B : I → Type}
    [∀ i,QCode (A i)] [∀ i,QCode (B i)] (f : ∀ i,A i → B i) :=
  ∀ ⦃J : Type⦄ ⦃j : J → I⦄ ⦃y : J → Word⦄, Refines m x y j →
    ∀ a : (t : J) → A (j t), Ready (m ∘ j) y a →
    Ready (m ∘ j) y (fun t => f (j t) (a t))
variable {I J : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
  {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
  {f : ∀ i,A i → B i}

theorem CanCall.via (h : CanCall m x f) (r : Refines m x y j) :
    CanCall (m ∘ j) y (fun t => f (j t)) :=
  fun ⦃_ _ _⦄ t => h (r.comp t)

theorem CanCall.atValue (h : CanCall m x f) {a : ∀ i,A i} (ha : Ready m x a) :
    Ready m x (fun i => f i (a i)) :=
  h (j:=id) (Fast.self m x) _ ha

theorem CanCall.fixed (m : I → Scale) (x : I → Word) (A : I → Type) [∀ i,QCode (A i)]
    {β : Type} [QCode β] (b : β) :
    CanCall m x (fun i (_ : A i) => b) :=
  fun ⦃_ _ _⦄ _ _ _ => Ready.fixed .. 
namespace Ready

theorem anyOf {S : (i:I) → Finset (A i)}
    (h : Ready m x S) (p : ∀ i,A i → Prop)
    (body : ∀ ⦃J : Type⦄ ⦃j : J → I⦄ ⦃y : J → Word⦄,
      Refines m x y j → ∀ a : (i:J) → A (j i),
      Ready (m ∘ j) y a → (∀ i,a i ∈ S (j i)) → Judge (m ∘ j) y (fun i => p (j i) (a i))) :
    Judge m x (fun i => ∃ a ∈ S i,p i a) :=
  (h.forAll (fun i b => ¬p i b) fun r b hb he => (body r b hb he).neg).neg.iff
    (fun _ => by simp)
end Ready
section
variable {S : ∀ i,Finset (A i)}
    {w : ∀ i,A i → ℚ} {F : ∀ i,Fam (A i)} {C : ∀ i,Book (A i)}
    {b : ∀ i,A i → Book (A i)}

theorem CanCall.book [∀ i,DecidableEq (A i)] (h : Ready m x F) (k d : ℕ) :
    CanCall m x (fun i => books (F i) k d) :=
  fun ⦃_ _ _⦄ r _ ha => (h.via r).book k d (k+1) d ha.singleton

theorem CanCall.cleared (h : CanCall m x w) (hs : Ready m x S) :
    Ready m x (fun i => Tickets.cleared (w i) (S i)) :=
  hs.setProd w fun r a ha _ => h r a ha

theorem CanCall.miss (h : CanCall m x w) (hf : Ready m x F) :
    Ready m x (fun i => Tickets.miss (w i) (F i)) :=
  hf.setProd (fun i => skip (w i)) (fun r _ ha _ =>
    (Ready.fixed _ _ (1:ℚ)).subRat ((h.via r).cleared ha))

theorem CanCall.safe (h : CanCall m x w) (hc : Ready m x C) :
    Judge m x (fun i => Tickets.safe (C i) (w i)) := by
  apply hc.forAll (fun i z => ∃ X ∈ z.2,∀ a ∈ X,w i a ≠ 0)
  intro J j y r z hz _
  apply hz.proj2.anyOf (fun i X => ∀ a ∈ X,w (j i) a ≠ 0)
  intro K k y' r' a ha _
  exact ha.forAll _ (fun r'' b hb _ =>
    ((h.via (r.comp r')) r'' b hb).ne (Ready.fixed _ _ (0:ℚ)))

theorem CanCall.evaluate (h : CanCall m x w) (hc : Ready m x C) :
    Ready m x (fun i => potential (C i) (w i)) :=
  hc.setSum (fun i z => Tickets.miss (w i) z.2)
    fun r _ hz _ => (h.via r).miss hz.proj2

theorem CanCall.live (h : CanCall m x w) (hs : Ready m x S) (hb : CanCall m x b) :
    Ready m x (fun i => Tickets.live (S i) (b i) (w i)) :=
  hs.keep (fun i a => w i a=0 ∧ Tickets.safe (b i a) (w i)) (fun r a ha _ =>
    ((h r a ha).eq (Ready.fixed _ _ (0:ℚ))).and ((h.via r).safe (hb r a ha)))

theorem CanCall.total {v : ∀ i,A i → ℚ} (h : CanCall m x w)
    (hs : Ready m x S) (hv : CanCall m x v) (hb : CanCall m x b) :
    Ready m x (fun i => Tickets.total (S i) (v i) (b i) (w i)) :=
  hs.setSum (fun i a => v i a*(w i a + potential (b i a) (w i))) (fun r a ha _ =>
    (hv r a ha).mul ((h r a ha).add ((h.via r).evaluate (hb r a ha))))

theorem CanCall.toggle [∀ i,DecidableEq (A i)] (h : CanCall m x w) {a : ∀ i,A i} (ha : Ready m x a) (q : ℚ) :
    CanCall m x (fun i => Tickets.toggle (w i) (a i) q) :=
  fun ⦃_ _ _⦄ r t ht => (ht.eq (ha.via r)).ite (Ready.fixed _ _ q) (h r t ht)
end
end Tempo.Joint


/-! Lookup -/
namespace Tempo.Joint
open Finset QCode Tickets
section
variable {α : Type} [DecidableEq α]
end
variable {I : Type} {A : I → Type} [∀ i,QCode (A i)]
  {m : I → Scale} {x : I → Word} [∀ i,DecidableEq (A i)]
  {w : ∀ i,A i → ℚ} {L : ∀ i,List (A i × ℚ)} {a : ∀ i,A i}

theorem CanCall.read_one (h : CanCall m x w) (hl : Ready m x L) (ha : Ready m x a) :
    Ready m x (fun i => read (w i) (L i) (a i)) := by
  have hb : Tame m x (fun i => w i (a i)) L (fun i => probe (a i)) := by
    apply Small.mono (((h.atValue ha).space.add hl.space).pull (Tail.i (l:=L)))
    intro t
    dsimp only
    rw [probe_eq]
    rcases by_entry (w t.i) t.t (a t.i) with hh|⟨e,he,hh⟩
    · rw [hh];exact Nat.le_add_right _ _
    rw [hh]
    exact ((room.snd _ e.1 e.2).trans (room.member _ (t.sub.subset he))).trans (Nat.le_add_left ..)
  refine (hl.induct (h.atValue ha) hb ?_).change fun _ => probe_eq _ _ _
  intro J j y r v q hv hq _
  exact ((ha.via r).eq hv.proj1).ite hv.proj2 hq

theorem CanCall.lookup (h : CanCall m x w) (hl : Ready m x L) :
    CanCall m x (fun i => read (w i) (L i)) :=
  fun ⦃_ _ _⦄ r _ ha => (h.via r).read_one (hl.via r) ha
end Tempo.Joint


/-! Decisions -/
namespace Tempo.Joint
open Finset QCode Tickets
section
variable {α : Type} [DecidableEq α] (T : (α → ℚ) → ℚ) (w : α → ℚ)
end
variable {I : Type} {A : I → Type} [∀ i,QCode (A i)]
  {m : I → Scale} {x : I → Word} [∀ i,DecidableEq (A i)]
  {w : ∀ i,A i → ℚ} {l : ∀ i,List (A i)}

theorem Tame.decisions (hl : Ready m x l) (T : ∀ i,(A i → ℚ) → ℚ)
    (w : ∀ i,A i → ℚ) :
    Tame m x (fun _ => []) l (fun i => record (T i) (w i)) := by
  let M := 12
  have bound := ((Small.const _ 4).add ((Small.const _ 2).mul hl.space)).add (Small.const _ M)
  have ht := hl.lengthBound.mul ((Small.const _ 4).add ((Small.const _ 2).mul bound))
  apply Small.mono (ht.pull (Tail.i (l:=l)))
  intro t
  dsimp only
  rw [record_eq]
  refine (room.total _ (x:=4+2*room (m t.i) (l t.i)+M) ?_).trans ?_
  · intro e he
    have hp := logged _ _ he
    have hh := room.member (m t.i) (t.sub.subset hp.1)
    have hv : room (m t.i) e.2 ≤ M := by
      unfold M
      rcases hp.2 with h|h <;> rw [h] <;> cases m t.i <;> decide
    exact (room.pair_le _ e.1 e.2).trans (by omega)
  rw [tape_length]
  exact Nat.mul_le_mul_right _ t.sub.length_le

theorem Ready.decisions (hl : Ready m x l) (hw : CanCall m x w)
    (T : ∀ i,(A i → ℚ) → ℚ)
    (ht : ∀ {J : Type} {j : J → I} {y : J → Word}, Refines m x y j →
      ∀ f : (t:J) → A (j t) → ℚ, CanCall (m ∘ j) y f →
      Ready (m ∘ j) y (fun t => T (j t) (f t))) :
    Ready m x (fun i => tape (T i) (w i) (l i)) := by
  refine (hl.induct (Ready.nil m x (fun i => A i × ℚ))
    (Tame.decisions hl T w) ?_).change fun _ => record_eq .. 
  intro J j y r a b ha hb _
  have hc := (hw.via r).lookup hb
  have h1 := ht r _ (hc.toggle ha 1)
  have h0 := ht r _ (hc.toggle ha 0)
  have hv := (h1.ratLe h0).ite (fixed _ _ (1:ℚ)) (fixed _ _ 0)
  exact (ha.zip hv).cons hb
variable {S : ∀ i,Finset (A i)} {F : ∀ i,Fam (A i)}
    {v : ∀ i,A i → ℚ}

theorem CanCall.tab (hs : Ready m x S) (hf : Ready m x F)
    (hv : CanCall m x v) (k d : ℕ) :
    Ready m x (fun i => (tabulate (S i) (F i) k d (v i)).held) ∧
    CanCall m x (fun i => (tabulate (S i) (F i) k d (v i)).bank) := by
  have hw := CanCall.fixed m x A (frac d)
  have hb := CanCall.book hf k d
  have hl := hs.serial.decisions hw (fun i => Tickets.total (S i) (v i) (books (F i) k d))
    (fun r _ hw' => hw'.total (hs.via r) (hv.via r) (hb.via r))
  refine ⟨(hw.lookup hl).live hs hb,?_⟩
  intro J j y r a ha
  exact (hb r a ha).image (fun _ => Prod.fst) (fun _ _ hz _ => hz.proj1)
end Tempo.Joint


/-! Lift -/
namespace Tempo.Joint
open Finset QCode Tickets
variable {I J : Type} {A : I → Type} [∀ i,QCode (A i)]
  {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
  {F : ∀ i,Fam (A i)} {C : ∀ i, Finset (A i)}
  {u : ∀ i, A i} {Z : ∀ i,Stage (A i)}
def Built (m : I → Scale) (x : I → Word) (Z : ∀ i,Stage (A i)) :=
  Ready m x (fun i => (Z i).held) ∧ CanCall m x (fun i => (Z i).bank)
def Offers (m : I → Scale) (x : I → Word) (t : ∀ i,Selection (A i)) :=
  Ready m x (fun i => (t i).kept) ∧ CanCall m x (fun i => (t i).tests)

theorem Built.via (h : Built m x Z) (r : Refines m x y j) :
    Built (m ∘ j) y (fun i => Z (j i)) := ⟨h.1.via r,h.2.via r⟩

theorem Ready.pick (hf : Ready m x F) :
    Ready m x (fun i => Tickets.pick (F i)) :=
  hf.serial.headD (Ready.vac m x A)
variable [∀ i,DecidableEq (A i)]
namespace Built

theorem cores (h : Built m x Z) (k : ℕ) :
    Ready m x (fun i => (Z i).cores k) :=
  (h.1.biUnion (fun i => (Z i).bank) (fun r a ha _ => h.2 r a ha)).keep
    (fun _ s => s.Nonempty ∧ s.card ≤ k)
    (fun _ _ hs _ => hs.inhabited.and (hs.card.natLe (Ready.fixed _ _ k)))

theorem lifts (h : Built m x Z) (hf : Ready m x F) (hc : Ready m x C) :
    Ready m x (fun i => (Z i).lifts (F i) (C i)) := by
  apply Ready.pick
  apply hf.keep (fun i s => C i ⊆ s ∧ ∀ a ∈ s \ C i, a ∉ (Z i).held)
  intro J j y r s hs _
  exact ((hc.via r).sub hs).and ((hs.diff (hc.via r)).forAll _
    (fun t a ha _ => (ha.setMem (h.1.via (r.comp t))).neg))

theorem options (h : Built m x Z) (k : ℕ) (hc : Ready m x C) :
    Ready m x (fun i => (Z i).options k (C i)) :=
  (h.cores k).keep (fun i s => s ⊆ C i) (fun r _ hs _ => hs.sub (hc.via r))

theorem residual (h : Built m x Z) (k : ℕ) (hc : Ready m x C) :
    Ready m x (fun i => (Z i).residual k (C i)) :=
  hc.diff (h.options k hc).pick

theorem right (h : Built m x Z) (k : ℕ) (hf : Ready m x F) :
    Ready m x (fun i => (Z i).right (F i) k) :=
  (hf.keep (fun i s => ((Z i).options k s).Nonempty)
    fun r _ hs _ => ((h.via r).options k hs).inhabited).image
      (fun i => (Z i).residual k) fun r _ hs _ => (h.via r).residual k hs

theorem owner (h : Built m x Z) (k : ℕ) (hf : Ready m x F) (hc : Ready m x C) :
    Ready m x (fun i => (Z i).owner (F i) k (C i)) :=
  (hf.keep (fun i s => ((Z i).options k s).Nonempty ∧ (Z i).residual k s=C i)
    fun r _ hs _ => ((h.via r).options k hs).inhabited.and
      (((h.via r).residual k hs).eq (hc.via r))).pick

theorem direct (h : Built m x Z) (k : ℕ) (hf : Ready m x F) (hu : Ready m x u) :
    Ready m x (fun i => (Z i).direct (F i) k (u i)) :=
  hf.keep (fun i s => u i ∈ s ∧ ¬((Z i).options k s).Nonempty)
    fun r _ hs _ => ((hu.via r).setMem hs).and ((h.via r).options k hs).inhabited.neg

theorem merge (h : Built m x Z) (k : ℕ) (hf : Ready m x F)
    {t w : ∀ i,Selection (A i)} (ht : Offers m x t) (hw : Offers m x w) :
    Offers m x (fun i => Tickets.merge (Z i) (F i) k (t i) (w i)) := by
  refine ⟨(h.1.inter ht.1).inter hw.1,?_⟩
  intro J j y r a ha
  have hd := (h.via r).direct k (hf.via r) ha
  have hl := (ht.2 r a ha).image (fun i => (Z (j i)).lifts (F (j i)))
    fun q _ hs _ => (h.via (r.comp q)).lifts (hf.via (r.comp q)) hs
  have hr := (hw.2 r a ha).image (fun i => (Z (j i)).owner (F (j i)) k)
    fun q _ hs _ => (h.via (r.comp q)).owner k (hf.via (r.comp q)) hs
  exact (hd.union hl).union hr
end Built

theorem choose_words (hs : Ready m x C) (hf : Ready m x F)
    {v : ∀ i,A i → ℚ} (hv : CanCall m x v) (k d : ℕ) :
    Offers m x (fun i => Tickets.select (C i) (v i) k d (F i)) := by
  induction k generalizing d F with
  | zero =>
    simp only [Tickets.select]
    exact ⟨hs,by intro J j y r a ha;exact Ready.vac ..⟩
  | succ k ih =>
    let z := fun i => tabulate (C i) (F i) (k+1) (4*d) (v i)
    have hz : Built m x z := CanCall.tab hs hf hv _ _
    simp only [Tickets.select]
    exact hz.merge k hf (ih (hz.cores k) _) (ih (hz.right k hf) _)
end Tempo.Joint


/-! Roster -/
namespace Tempo.Joint
open QCode Tickets Finset
section
variable {α β : Type} [DecidableEq α] [DecidableEq β] [QCode α] [QCode β]
end
section
variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (B i)]
    {m : I → Scale} {x : I → Word} {S : ∀ i,Finset (A i)}
    {Y : ∀ i,Finset (B i)} {Z : ∀ i,Selection (A i)}
    {L : ∀ i,List (Page (A i) (B i))} {f : ∀ i,B i → Finset (A i)}
omit [(i : I) → DecidableEq (A i)] in
theorem Ready.clock (h : Ready m x S) (d : ℕ) :
    Ready m x (fun i => tickList (S i) d) :=
  (Ready.fixed _ _ (0:ℕ)).cons (h.serial.map
    (fun _ _ => List.replicate ((2*d)^2) (0:ℕ)) (fun _ _ _ _ => Ready.fixed ..)).flatten
omit [(i : I) → DecidableEq (B i)] in
theorem Ready.charge (h : Ready m x L) (d : ℕ) :
    CanCall m x (fun i => Tempo.charge d (L i)) := by
  intro J j y r a ha
  let fee := fun i (z : Page (A (j i)) (B (j i))) =>
    if a i ∈ z.image Prod.fst then (0:ℚ) else 1
  have hc : Ready (m ∘ j) y (fun i => ((L (j i)).map (fee i)).sum) := by
    apply Ready.sum
    apply (h.via r).map
    intro K k z q b hb _
    have hp := hb.image (fun _ => Prod.fst) (fun _ _ hx _ => hx.proj1)
    exact ((ha.via q).setMem hp).ite (fixed _ _ (0:ℚ)) (fixed _ _ 1)
  exact (hc.subRat (((h.via r).length.coe).mul (fixed _ _ (frac d)))).ratMax (fixed _ _ 0)
end
end Tempo.Joint


/-! Labels -/
namespace Tempo.Joint
open Finset QCode Tickets
section
variable {α : Type}
end
variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    {m : I → Scale} {x : I → Word} {C : ∀ i, Finset (A i)}
    {Y : ∀ i,Finset (B i)} {Z : ∀ i,Selection (A i)} {f : ∀ i,B i → Finset (A i)}

theorem Ready.take_one {L : ∀ i,List (A i)} (h : Ready m x L) :
    Ready m x (fun i => (L i).take 1) := by
  have ht := Tame.sub h (fun _ => takeStep)
    (by intro i t;rw [take_eq,List.length_take];exact min_le_right ..)
    (by intro i t;rw [take_eq];exact List.take_subset ..)
  exact (h.induct (Ready.nil m x A) ht (fun _ _ _ ha _ _ =>
    ha.cons (Ready.nil ..))).change fun _ => take_eq _
variable [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (B i)]

theorem CanCall.first (hf : CanCall m x f) (hy : Ready m x Y) (hc : Ready m x C) :
    Ready m x (fun i => Tickets.first (Y i) (f i) (C i)) :=
  (hy.keep (fun i a => f i a=C i) fun r a ha _ =>
    (hf r a ha).eq (hc.via r)).serial.take_one.toSet

theorem Offers.show (hz : Offers m x Z) (hy : Ready m x Y) (hf : CanCall m x f) :
    Ready m x (fun i => showOne (Y i) (f i) (Z i)) := by
  apply hz.1.image
  intro J j y u a ha _
  exact ha.zip ((hz.2 u a ha).biUnion _ (fun v _ hc _ =>
     (hf.via (u.comp v)).first (hy.via (u.comp v)) hc))

theorem write_step (hc : Ready m x C) (hy : Ready m x Y) (hf : CanCall m x f)
    (k d : ℕ) {T : I → ℕ} {L : ∀ i,List (Page (A i) (B i))} (h : Ready m x L) :
    Ready m x (fun i => write (C i) (Y i) (f i) k d (T i) (L i)) :=
  ((choose_words hc (hy.image f (fun r a ha _ => hf r a ha)) (h.charge d) k d).show hy hf).cons h
end Tempo.Joint


/-! Series -/
namespace Tempo.Joint
open Finset QCode Tickets
section
variable {α β : Type} [QCode α] [QCode β]
variable [DecidableEq α] [DecidableEq β]
end
variable {I : Type} {A B : I → Type} [∀ i,QCode (A i)] [∀ i,QCode (B i)]
    [∀ i,DecidableEq (A i)] [∀ i,DecidableEq (B i)]
    {m : I → Scale} {x : I → Word} {C : ∀ i, Finset (A i)}
    {Y : ∀ i,Finset (B i)} {f : ∀ i,B i → Finset (A i)}

theorem Ready.series (hc : Ready m x C) (hy : Ready m x Y) (hf : CanCall m x f)
    (k d : ℕ) : Ready m x (fun i =>
      (Tickets.series (C i) ((Y i).image (f i)) k (2*d) (steps (C i).card d)).map
        (showOne (Y i) (f i))) := by
  have ht := hc.clock d
  have hs := hy.space.mul ((Small.const _ 4).add ((Small.const _ 2).mul hy.space))
  have hp := ((Small.const _ 4).add ((Small.const _ 2).mul hc.space)).add hs
  have hb := hc.space.mul ((Small.const _ 4).add ((Small.const _ 2).mul hp))
  have hw := ht.lengthBound.mul ((Small.const _ 4).add ((Small.const _ 2).mul hb))
  let p := fun i => write (C i) (Y i) (f i) k (2*d)
  have he : Tame m x (fun _ => []) (fun i => tickList (C i) d) p := by
    apply Small.mono (hw.pull (Tail.i (l:=fun i => tickList (C i) d)))
    intro t
    exact (sequence_bound (m t.i) _ _ _ _ _ t.t).trans (Nat.mul_le_mul_right _ t.sub.length_le)
  have h := ht.induct (Ready.nil m x (fun i => Page (A i) (B i))) he
    (fun r a _ _ hl _ => write_step (hc.via r) (hy.via r) (hf.via r) k (2*d) (T:=a) hl)
  apply h.change
  intro i
  dsimp only [p]
  rw [written,ticks]
end Tempo.Joint
