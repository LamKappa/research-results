import RP.SF167.TimeExtend
namespace Tempo
open QCode Finset R67
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}

variable {es : ∀ i,List (E i)} {h : ∀ i,History (E i)}

open R67.Net R67.Split
variable {A B H W : ∀ i,Finset (V i)} {N L : ∀ i,Finset (E i)}
    {p b₀ : ∀ i,V i → ℚ} {w : ∀ i,E i → ℚ} {t : I → ℚ}
    {q : ∀ i,V i → V i → ℚ}
    {Z : ∀ i,Finset (TrialID (V i) (E i))} {id₁ : ∀ i,TrialID (V i) (E i)}

open R67.Net.Band R67.Net.Collection
variable {u v : ∀ i,V i} {ptr : ∀ i,V i × V i}
    {cl : ∀ i,Desk.Claim (V i) (E i)} {cl' : ∀ i,Desk.Claim (V i) (E i)}
    {f : ∀ i,Desk.Sheet (V i) (E i)}
    {bs : ∀ i,List (Finset (V i) × Finset (V i))}
    {desk : ∀ i,Desk.Printed (V i) (E i)}
    {l : ∀ i,List (V i × V i)} {tr : ∀ i,V i → V i → Desk.Note (V i) ℚ}

variable {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {M : ∀ i,Finset (T i)} {Y : ∀ i,T i → ℚ} {i₀ : ∀ i,T i}
theorem Ready.downstairs [∀ i,Fintype (T i)] (hm : Ready m x M) (hy : CanCall m x Y) :
    Ready m x (fun i => Desk.below (Y i) (M i)) := by
  have ha := hm.mapSet (fun i => Desk.lower (Y i) (M i)) (fun u a ha =>
    (hm.via u).keep _ (fun s _ hb _ => (hy (u.comp s) _ hb).ratLe ((hy u _ ha).via s)))
  have hz : Ready m x (fun i => Desk.cuts (Y i) (M i)) := by
    apply ha.keep
    intro J j y u K hk _
    have hs := hm.via u
    apply (hk.strict hs).and
    apply hk.forAll
    intro H h x' v a hp _
    apply ((hs.diff hk).via v).forAll
    intro X x z w b hr _
    exact ((Ready.fixed m z (Band.gap)).mul
      (hy ((u.comp v).comp w) _ (hp.via w))).ratLe (hy ((u.comp v).comp w) _ hr)
  exact hz.biUnion (fun _ => id) (fun _ _ h _ => h)

namespace Flight
noncomputable section
open scoped Classical
def lowBand {T : Type} (p : T → ℚ) (S : Finset T) :=
  S.filter fun a => p a ≤ Band.gap * ((firstMin id (S.image p).serial).getD 0)

def deeper {T : Type} [DecidableEq T] (p : T → ℚ) (S : Finset T) :=
  S \ lowBand p S

def score {T : Type} [DecidableEq T] (p : T → ℚ) (a : T)
    (S : Finset T) (r : ℕ) := if S.Nonempty then
    if a ∈ lowBand p S then 0 else r+1 else 0

theorem score_le {T : Type} [DecidableEq T] (p : T → ℚ) (a : T)
    (l : List (Finset T)) : l.foldr (score p a) 0 ≤ l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.foldr_cons,score,List.length_cons]
    split_ifs <;> omega

theorem earns {T : Type} [DecidableEq T] (p : T → ℚ) (a : T)
    (n : ℕ) (S : Finset T) :
    (trail (deeper p) n S).foldr (score p a) 0=Desk.labels p n S a := by
  induction n generalizing S with
  | zero => rfl
  | succ n ih =>
    rw [trail,List.foldr_cons,ih,score,Desk.labels]
    by_cases hs : S.Nonempty
    · rw [ite_eq_left hs,dite_eq_left hs]
      simp only [deeper,lowBand,minimum_set _ (hs.image p)]
    rw [ite_eq_right hs,dite_eq_right hs]
end
end Flight
open Flight

omit [(i : I) → DecidableEq (T i)] in
theorem Ready.floorBand (hm : Ready m x M) (hy : CanCall m x Y) :
    Ready m x (fun i => Flight.lowBand (Y i) (M i)) := by
  have hh := (hm.mapSet Y (fun u a h => hy u a h)).serial
  have hv := (hh.least (f:=fun _ => id) fun ⦃_ _ _⦄ _ _ h => h).fromOption (Ready.fixed _ _ 0)
  exact hm.keep _ fun u _ ha _ =>
    (hy u _ ha).ratLe ((Ready.fixed _ _ (Band.gap)).mul (hv.via u))

theorem Ready.labelUp (hm : Ready m x M) (hy : CanCall m x Y)
    (hi : Ready m x i₀) :
    Ready m x (fun i => Desk.labels (Y i) (M i).card (M i) (i₀ i)) := by
  have ht := hm.subsets.trail (f:=fun i => deeper (Y i)) hm.serial hm
    (fun _ => Subset.rfl) (fun _ _ h => Subset.trans sdiff_subset h)
    (fun r _ hs _ => hs.diff (hs.floorBand (hy.via r)))
  have hs := (Capped.nat (m:=m) (x:=x) ht.lengthBound).tame
    (f:=fun i => score (Y i) (i₀ i)) (v:=fun _ => 0)
    (fun i t he => (score_le ..).trans he.length_le)
  refine (ht.induct (Ready.fixed m x 0) hs ?_).change ?_
  · intro J j y u S z hs hz _
    exact hs.inhabited.ite (((hi.via u).setMem (hs.floorBand (hy.via u))).ite
      (Ready.fixed ..) (hz.addNat (Ready.fixed ..))) (Ready.fixed ..)
  intro i
  rw [earns,length_serial]
end Tempo
