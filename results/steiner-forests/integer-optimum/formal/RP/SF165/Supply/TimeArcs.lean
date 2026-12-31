import RP.SF165.Supply.TimeMenu

/-! Computing all directly offered pieces and recovering the chosen
ordered plan with its actual shortfall. -/
namespace R65.Supply.Cost
noncomputable section
open Tempo (Scale Word)
open Tempo.Joint
open QCode Finset
open R67 hiding Net Menu Width Pouch center packSize prec Setup
open R65.Supply.Sale
open scoped Classical

variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i,V i} {e : ∀ i,E i} {d : ∀ i,D i}
    {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Menu (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}

open R67.Parcel (Spec)
open Sale.Bucket
open R67.Net.Band (plans)

omit [∀ i,DecidableEq (D i)] in
theorem direct (hg : Given m x g) (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => Sale.direct (g i) (a i) (b i)) :=
  ((Ready.fixed _ _ (Cfg.phys/R67.p)).mul (hg.direct ha hb)).change (fun i => by
    unfold Sale.direct R67.Parcel.direct
    rw [← mul_assoc,div_mul_cancel₀ _ R67.p_pos.ne'])

omit [∀ i,DecidableEq (D i)] in
theorem joint (hg : Given m x g) (hq : Ready m x q) (hr : Ready m x r) :
    Ready m x (fun i => Sale.jointPrice (g i) (q i) (r i)) :=
  hg.points.square hg.points _ (fun j _ _ ha hb =>
    let h := hg.via j
    (direct h ha hb).ratMin (((hq.via j).cell h.points h.points ha hb).add (hr.via j)))

omit [∀ i,DecidableEq (D i)] [∀ i,DecidableEq (T i)]
  [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (V i)] in
theorem entry {w : ∀ i,Option (D i)} (hg : Given m x g) (hf : CanCall m x f)
    (hi : Ready m x i₀) (hw : Ready m x w) :
    Ready m x (fun i => Sale.entry (g i) (f i) (i₀ i) (w i)) :=
  (headAt hg (packet (hf.atValue hi) hw) center).proj1

omit [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (D i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (T i)] in
theorem witnessed (hg : Given m x g) (hf : CanCall m x f)
    (hb : Ready m x B) (hs : Ready m x S) :
    Judge m x (fun i => Sale.witnessed (g i) (f i) (B i) (S i)) := by
  apply hb.forAll
  intro J j y r z hz _
  have hu := selected (hg.via r) (hf.via r) (hs.via r) hz
  exact covers (hg.via r) (hs.via r) (packet (hf r z hz) hu)

omit [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (D i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (T i)] in
theorem adjustment (hg : Given m x g) (hf : CanCall m x f)
    (hb : Ready m x B) (hs : Ready m x S) :
    Ready m x (fun i => Sale.adjustment (g i) (f i) (B i) (S i)) :=
  hb.setSum _ (fun r z hz _ => fee (hf r z hz)
    (selected (hg.via r) (hf.via r) (hs.via r) hz))

omit [∀ i,DecidableEq (T i)] in
theorem admit (hg : Given m x g) (hf : CanCall m x f)
    (ht : Ready m x t) (ha : Ready m x a) (hb : Ready m x b) (hz : Ready m x B)
    (hv : Ready m x S) :
    Judge m x (fun i => Sale.admissible (g i) (f i) (t i) (a i) (b i) (B i) (S i)) := by
  apply Judge.and (hb.setMem hv)
  apply Judge.and (witnessed hg hf hz hv)
  apply Judge.and
  · apply hz.forAll
    intro J j y r u hu _
    have h0 := (menu_choices (hf r u hu)).toSet
    refine (h0.forAll (fun i w => Sale.direct (g (j i)) (a (j i))
      (Sale.entry (g (j i)) (f (j i)) (u i) w) ≤ t (j i) ∧
      (g (j i)).walk univ (a (j i)) (Sale.entry (g (j i)) (f (j i)) (u i) w))
        ?_).iff (fun i => by simp)
    intro K k x q w hw _
    have h := hg.via (r.comp q)
    have h₁ := entry h (hf.via (r.comp q)) (hu.via q) hw
    exact ((direct h (ha.via (r.comp q)) h₁).ratLe (ht.via (r.comp q))).and
      (h.walk h.edges (ha.via (r.comp q)) h₁)
  apply hz.forAll
  intro J j y r u hu _
  have h0 := (menu_choices (hf r u hu)).toSet
  refine (h0.forAll (fun i w => Sale.direct (g (j i))
    (Sale.entry (g (j i)) (f (j i)) (u i) w) (b (j i)) ≤ t (j i) ∧
    (g (j i)).walk univ (Sale.entry (g (j i)) (f (j i)) (u i) w) (b (j i)))
      ?_).iff (fun i => by simp)
  intro K k x q w hw _
  have h := hg.via (r.comp q)
  have h₁ := entry h (hf.via (r.comp q)) (hu.via q) hw
  exact ((direct h h₁ (hb.via (r.comp q))).ratLe (ht.via (r.comp q))).and
    (h.walk h.edges h₁ (hb.via (r.comp q)))

theorem items (hg : Given m x g) (hf : CanCall m x f) (hm : Ready m x M)
    (hq : Ready m x q) (hr : Ready m x r) (ht : Ready m x t) (k n : ℕ) :
    Ready m x (fun i => Sale.pieces (g i) (f i) (M i) (q i) (r i) (t i) k n) := by
  apply (hg.points.productSet (hg.points.productSet (hm.picks k))).biUnion
  intro J j y u o ho _
  have h := hg.via u
  have hl := h.plans h.edges ((joint hg hq hr).via u) ho.proj1.singleton n
  have hx := hl.keep (fun i v => Sale.admissible (g (j i)) (f (j i)) (t (j i)) (o i).1
      (o i).2.1 (o i).2.2 v.1) (fun v _ hz _ =>
    admit ((hg.via u).via v) (hf.via (u.comp v)) (ht.via (u.comp v))
      (ho.proj1.via v) (ho.proj2.proj1.via v) (ho.proj2.proj2.via v) hz.proj1)
  exact hx.image _ fun v _ hz _ => (ho.proj1.via v).zip ((ho.proj2.proj1.via v).zip
    ((ho.proj2.proj2.via v).zip (hz.proj2.add (adjustment (h.via v)
      (hf.via (u.comp v)) (ho.proj2.proj2.via v) hz.proj1))))

omit [∀ i,DecidableEq (T i)] in
theorem pointer (hg : Given m x g) (hf : CanCall m x f)
    (hq : Ready m x q) (hr : Ready m x r) (ht : Ready m x t) (n : ℕ)
    (ha : Ready m x a) (hb : Ready m x b) (hs : Ready m x B) (hc : Ready m x c) :
    Ready m x (fun i =>
      Dispatch.pointer (g i) (f i) (q i) (r i) (t i) n (a i) (b i) (B i) (c i)) := by
  have hl := hg.scripts hg.edges (joint hg hq hr) ha.singleton n
  have he := hl.keep (fun i v => v.1.2 + Sale.adjustment (g i) (f i) (B i) v.1.1=c i ∧
    Sale.admissible (g i) (f i) (t i) (a i) (b i) (B i) v.1.1)
    (fun u _ hv _ => (hv.proj1.proj2.add (adjustment (hg.via u) (hf.via u)
       (hs.via u) hv.proj1.proj1)).eq (hc.via u) |>.and
      (admit (hg.via u) (hf.via u) (ht.via u) (ha.via u) (hb.via u) (hs.via u) hv.proj1.proj1))
  exact he.serial.headOpt.fromOption
    (((Ready.vac m x V).zip (Ready.fixed _ _ (0:ℚ))).zip (Ready.nil ..))

omit [∀ i,DecidableEq (T i)] in
theorem radius (hm : Ready m x M) (hy : CanCall m x Y) (C : Dial) :
    Ready m x (fun i => Dispatch.radius C (Y i) (M i)) :=
  (Ready.fixed _ _ C.lamp.radius).mul (hm.highest hy)
omit [∀ i,DecidableEq (T i)] in
theorem top (hm : Ready m x M) (hy : CanCall m x Y) (C : Dial) :
    Ready m x (fun i => Bucket.top C (Y i) (M i)) :=
  (Ready.fixed _ _ 4).mul (radius hm hy C)

theorem primitive (hg : Given m x g) (hf : CanCall m x f)
    (hy : CanCall m x Y) (C : Dial) (hl : Ready m x L) (hm : Ready m x M)
    (hq : Ready m x q) :
    Ready m x (fun i => Bucket.primitive (g i) (f i) (Y i) C (L i) (M i) (q i)) :=
  items hg hf hm hq (top hl hy C) (radius hm hy C) _ _
omit [∀ i,DecidableEq (T i)] in
theorem allowance (hy : CanCall m x Y) :
    CanCall m x (fun i => Net.allowanceRate (Y i)) :=
  fun ⦃_ _ _⦄ u a ha => (Ready.fixed _ _ R65.Supply.prec).mul (hy u a ha)

end
end R65.Supply.Cost
