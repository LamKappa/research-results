import RP.SF167.TimeScripts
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

namespace Given

theorem items (hg : Given m x g) (hf : CanCall m x f) (hm : Ready m x M)
    (hq : Ready m x q) (hr : Ready m x r) (ht : Ready m x t) (k n : ℕ) :
    Ready m x (fun i => pieces (g i) (f i) (M i) (q i) (r i) (t i) k n) := by
  apply (hg.points.productSet (hg.points.productSet (hm.picks k))).biUnion
  intro J j y u o ho _
  have h := hg.via u
  have hl := h.plans h.edges ((hg.joint hq hr).via u) ho.proj1.singleton n
  have hx := hl.keep (fun i => admissible (g (j i)) (f (j i)) (t (j i)) (o i).1
      (o i).2.1 (o i).2.2) (fun v _ hz _ =>
    ((hg.via u).via v).admitPair (hf.via (u.comp v)) (ht.via (u.comp v))
      (ho.proj1.via v) (ho.proj2.proj1.via v) (ho.proj2.proj2.via v) hz)
  exact hx.image _ fun v _ hz _ => (ho.proj1.via v).zip ((ho.proj2.proj1.via v).zip
    ((ho.proj2.proj2.via v).zip hz.proj2))

omit [(i : I) → DecidableEq (T i)] in
theorem pointer (hg : Given m x g) (hf : CanCall m x f)
    (hq : Ready m x q) (hr : Ready m x r) (ht : Ready m x t) (n : ℕ)
    (ha : Ready m x a) (hb : Ready m x b) (hs : Ready m x B) (hc : Ready m x c) :
    Ready m x (fun i =>
      Dispatch.pointer (g i) (f i) (q i) (r i) (t i) n (a i) (b i) (B i) (c i)) := by
  have hl := hg.scripts hg.edges (hg.joint hq hr) ha.singleton n
  have he := hl.keep (fun i v => v.1.2=c i ∧
    admissible (g i) (f i) (t i) (a i) (b i) (B i) v.1)
    (fun u _ hv _ => (hv.proj1.proj2.eq (hc.via u)).and
      ((hg.via u).admitPair (hf.via u) (ht.via u) (ha.via u) (hb.via u) (hs.via u) hv.proj1))
  exact he.serial.headOpt.fromOption
    (((Ready.vac m x V).zip (Ready.fixed _ _ (0:ℚ))).zip (Ready.nil ..))

end Given

omit [(i : I) → DecidableEq (T i)] in
theorem Ready.highest (hm : Ready m x M) (hy : CanCall m x Y) :
    Ready m x (fun i => Net.peak (Y i) (M i)) := by
  have hz := (Ready.fixed m x (0:ℚ)).insert (hm.mapSet Y (fun u a ha => hy u a ha))
  exact hz.peak.change fun _ => dite_eq_left (insert_nonempty ..)

omit [(i : I) → DecidableEq (T i)] in
theorem Ready.radius (hm : Ready m x M) (hy : CanCall m x Y) (C : Dial) :
    Ready m x (fun i => Dispatch.radius C (Y i) (M i)) :=
  (Ready.fixed _ _ C.lamp.radius).mul (hm.highest hy)

omit [(i : I) → DecidableEq (T i)] in
theorem Ready.top (hm : Ready m x M) (hy : CanCall m x Y) (C : Dial) :
    Ready m x (fun i => Bucket.top C (Y i) (M i)) :=
  (Ready.fixed _ _ 4).mul (hm.radius hy C)

theorem Given.primitive (hg : Given m x g) (hf : CanCall m x f)
    (hy : CanCall m x Y) (C : Dial) (hl : Ready m x L) (hm : Ready m x M)
    (hq : Ready m x q) :
    Ready m x (fun i => Bucket.primitive (g i) (f i) (Y i) C (L i) (M i) (q i)) :=
  hg.items hf hm hq (hl.top hy C) (hm.radius hy C) _ _

omit [(i : I) → DecidableEq (T i)] in
theorem CanCall.allowance (hy : CanCall m x Y) :
    CanCall m x (fun i => allowanceRate (Y i)) :=
  fun ⦃_ _ _⦄ u a ha => (Ready.fixed _ _ R67.prec).mul (hy u a ha)

omit [(i : I) → DecidableEq (V i)] [(i : I) → Fintype (V i)] [(i : I) → DecidableEq (T i)] in
theorem CanCall.device (hu : CanCall m x U) (hy : CanCall m x Y)
    (W : ∀ i,Finset (Spec (V i) (T i))) :
    Circuit m x (fun i => Parcel.device (W i) (U i) (Y i)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro J j y r a ha;exact ha.coerce.proj1
  · intro J j y r a ha;exact ha.coerce.proj2.proj1
  · intro J j y r a ha;exact ha.coerce.proj2.proj2.proj1
  intro J j y r a ha
  have h := ha.coerce.proj2.proj2
  exact (h.proj2.subRat (h.proj1.setSum _ (fun v b hb _ => hu (r.comp v) b hb))).add
    (h.proj1.setSum _ (fun v b hb _ => hy (r.comp v) b hb))

end Tempo
