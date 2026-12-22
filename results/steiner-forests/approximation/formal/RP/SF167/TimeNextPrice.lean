import RP.SF167.TimePrimitives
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
open R67.Parcel R67.Parcel.Dispatch R67.Net.Band
variable {T : I → Type} [∀ i,QCode (T i)] [∀ i,DecidableEq (T i)]
    {f : ∀ i,T i → Pouch (D i)}
    {Y U : ∀ i,T i → ℚ} {q : ∀ i,V i → V i → ℚ}
    {M L B : ∀ i,Finset (T i)} {i₀ : ∀ i,T i}
    {r c t : I → ℚ}
open R67.Net Bucket


def routeTicks {A : Type} [QCode A] (Z : Finset A) :=
  (0:ℕ) :: (List.range Z.serial.length ++ List.range Z.serial.length)

theorem tick_count {A : Type} [QCode A] (Z : Finset A) :
    (routeTicks Z).length=2*Z.card+1 := by
  simp only [routeTicks,List.length_cons,List.length_append,List.length_range,length_serial]
  omega

omit [(i : I) → DecidableEq (T i)] in
theorem Ready.ticks (hm : Ready m x M) :
    Ready m x (fun i => routeTicks (M i)) :=
  (Ready.fixed m x (0:ℕ)).cons (hm.serial.range.append hm.serial.range)

theorem Ready.routeList {W : ∀ i,Finset (Spec (V i) (T i))}
    (hv : Ready m x (fun i => (univ:Finset (V i)))) (hw : Ready m x W)
    (hu : CanCall m x U) (hy : CanCall m x Y) (C : Dial) (hm : Ready m x M)
    (ha : Ready m x a) (hb : Ready m x b) :
    Ready m x (fun i => result (Parcel.device (W i) (U i) (allowanceRate (Y i)))
      (window C) (2*(M i).card+1) (a i) (b i)) :=
  ((hu.device hy.allowance W).path hv hw.members (window C) hm.ticks ha hb).change fun i =>
    by rw [tick_count]

omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] [(i : I) → DecidableEq (T i)] in
theorem Ready.failing {W : ∀ i, Finset (Spec (V i) (T i))}
    (hw : Ready m x W) (hu : CanCall m x U) :
    Ready m x (fun i => Dispatch.failing (U i) (W i)) :=
  (hw.keep _ (fun s _ hz _ =>
    hz.proj2.proj2.proj2.ratLt (hz.proj2.proj2.proj1.setSum _ fun p v hv _ =>
      hu (s.comp p) v hv))).serial.headOpt

theorem Given.nextPrice (hg : Given m x g) (hf : CanCall m x f)
    (hy : CanCall m x Y) (hu : CanCall m x U) (C : Dial)
    (hl : Ready m x L) (hm : Ready m x M) (hq : Ready m x q) :
    Ready m x (fun i => nextQuote (g i) (f i) (L i) (M i) (q i) (Y i) (U i) C) := by
  let W := fun i => Bucket.primitive (g i) (f i) (Y i) C (L i) (M i) (q i)
  have hw : Ready m x W := hg.primitive hf hy C hl hm hq
  let Z := fun i => Parcel.device (W i) (U i) (allowanceRate (Y i))
  have hd : Circuit m x Z := hu.device hy.allowance W
  let p := fun i (a b : V i) => (Z i).fee (result (Z i) (window C) (2*(M i).card+1) a b)
  have ht := hg.points.square hg.points p (fun r _ _ ha hb =>
    hd.fee r _ ((hg.points.via r).routeList (hw.via r)
      (hu.via r) (hy.via r) C (hm.via r) ha hb))
  apply ht.change
  intro i
  simp only [nextQuote]
  rw [Desk.square_eq (by simp)]
end Tempo
