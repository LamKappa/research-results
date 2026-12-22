import RP.SF167.TimeDevice
namespace Tempo
open R67 R67.Parcel R67.Parcel.Dispatch Finset QCode
variable {I J : Type} {m : Scale} {x : I → Word} {y : J → Word} {j : J → I}
    {V T G : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (T i)] [∀ i,QCode (G i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (T i)] [∀ i,DecidableEq (G i)]
    {z : ∀ i, Device (V i) (T i) (G i)}
    {k : ℕ} {w : ∀ i, Memory (G i) k}
    {u v : ∀ i,V i} {a : ∀ i,G i}


variable [∀ i,Fintype (G i)] [∀ i,Fintype (V i)]
    {R : ∀ i, Registry (V i) (G i) k}

theorem ports (m : Scale) (x : I → Word) (k : ℕ)
    (hg : Ready m x (fun i => (univ:Finset (G i)))) :
    Ready m x (fun i => (univ:Finset (Memory (G i) k))) :=
  hg.option.maps (Ready.none ..)

theorem idleTable (m : Scale) (x : I → Word)
    (hv : Ready m x (fun i => (univ:Finset (V i))))
    (hg : Ready m x (fun i => (univ:Finset (G i)))) (k : ℕ) :
    Ready m x (fun i (u v : V i) (_ : Memory (G i) k) => idle (Γ:=G i) u v) := by
  apply hv.square hv
  intro J j y r a b ha hb
  have he := (ha.eq hb).ite (Ready.nil m y (fun i => G (j i))).singleton
    (Ready.vac m y (fun i => List (G (j i))))
  exact ((ports m x k hg).via r).table fun ⦃_ _ _⦄ s _ _ => he.via s

namespace Circuit
theorem expand (h : Circuit m x z)
    (hv : Ready m x (fun i => (univ:Finset (V i))))
    (hg : Ready m x (fun i => (univ:Finset (G i))))
    (hr : Ready m x R) (ha : Ready m x u) (hb : Ready m x v) (hw : Ready m x w) :
    Ready m x (fun i => Dispatch.expand (z i) (w i) (u i) (v i) (R i)) := by
  have hinit := (ha.eq hb).ite (Ready.nil m x G).singleton
    (Ready.vac m x (fun i => List (G i)))
  apply hinit.union
  apply hg.biUnion
  intro J j y r b h₁ _
  have hs := hv.via r
  have he := (h.via r).permits (hg.via r) (hw.via r) h₁
  have hy := (h.via r).shift (hw.via r) h₁
  have h₂ := (hr.via r).cell hs hs (h.dst r b h₁) (hb.via r)
  have hd := (ports _ _ k (hg.via r)).readTable h₂ hy
  exact (((h.src r b h₁).eq (ha.via r)).and he).ite
    (hd.image _ fun s _ ht _ => (h₁.via s).cons ht) (Ready.vac ..)

def next {V T G : Type} [DecidableEq V] [DecidableEq G] [QCode G] [Fintype G] [DecidableEq T]
    (d : Device V T G) (t : Registry V G k) : Registry V G k :=
  fun a b w => least d (Dispatch.expand d w a b t)

theorem step (h : Circuit m x z)
    (hv : Ready m x (fun i => (univ:Finset (V i))))
    (hg : Ready m x (fun i => (univ:Finset (G i))))
    (hr : Ready m x R) : Ready m x (fun i => next (z i) (R i)) := by
  apply hv.square hv
  intro J j y r a b ha hb
  apply (ports m y k (hg.via r)).table
  intro K p q r' w hw
  have hs := h.via (r.comp r')
  exact hs.cheapest (hs.expand (hv.via (r.comp r')) (hg.via (r.comp r'))
    (hr.via (r.comp r')) (ha.via r') (hb.via r') hw)

theorem layers_eq {V T G : Type} [DecidableEq V] [DecidableEq G] [QCode G] [Fintype G]
    [DecidableEq T] [QCode V] [Fintype V] (d : Device V T G) (k n : ℕ) :
    (next d)^[n] (fun a b (_ : Memory G k) => idle a b) = table d k n := by
  induction n with
  | zero => rw [table_zero];rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,table_succ];rfl

theorem windows (h : Circuit m x z)
    (hv : Ready m x (fun i => (univ:Finset (V i))))
    (hg : Ready m x (fun i => (univ:Finset (G i))))
    (k : ℕ) {L : I → List ℕ} (hlt : Ready m x L) :
    Ready m x (fun i => table (z i) k (L i).length) := by
  have hpaths := ((Capped.uni hg).list hlt.lengthBound).sets (Small.const _ 1)
  have cap := Capped.table hv (Capped.table hv (Capped.table (ports _ _ k hg) hpaths))
  refine (cap.iterations (f:=fun i => next (z i)) hlt (idleTable _ _ hv hg k) ?_ ?_).change
    (fun _ => layers_eq ..)
  · intro i t ht a b w
    rw [layers_eq]
    exact ⟨table_one ..,fun _ he => ⟨(table_sound he).2.2.trans ht,fun _ _ => trivial⟩⟩
  exact fun r _ hr _ => (h.via r).step (hv.via r) (hg.via r) hr

theorem path (h : Circuit m x z)
    (hv : Ready m x (fun i => (univ:Finset (V i))))
    (hg : Ready m x (fun i => (univ:Finset (G i))))
    (k : ℕ) {L : I → List ℕ} (hlt : Ready m x L) (ha : Ready m x u) (hb : Ready m x v) :
    Ready m x (fun i => result (z i) k (L i).length (u i) (v i)) := by
  have ht := (h.windows hv hg k hlt).cell hv hv ha hb
  have he : Ready m x (fun i (_ : Fin k) => (none : Option (G i))) :=
    Ready.assign _ fun _ => Ready.none ..
  exact ((ports _ _ k hg).readTable ht he).serial.headOpt.fromOption (Ready.nil ..)
end Circuit
end Tempo
