import RP.SF165.Public.Names
import RP.SF167.SyncEvent

namespace R65.Public.Cost
noncomputable section
open R67 Finset QCode Tempo.Sweep Tempo.Joint
open scoped Classical
variable {I J : Type} {V E D : I → Type}
    [∀ i,QCode (V i)] [∀ i,QCode (E i)] [∀ i,QCode (D i)]
    [∀ i,DecidableEq (V i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (D i)]
    [∀ i,Fintype (V i)] [∀ i,Fintype (E i)] [∀ i,Fintype (D i)]
    {m : I → Tempo.Scale} {x : I → Tempo.Word} {y : J → Tempo.Word} {j : J → I}
    {g : ∀ i,Net (V i) (E i) (D i)}
    {P F : ∀ i,Finset (E i)} {S : ∀ i,Finset (V i)}
    {a b : ∀ i, V i} {e : ∀ i,E i} {d : ∀ i,D i}
    {l : ∀ i,List (Line (E i))} {r : ∀ i,D i → ℕ}
variable (hg : Given m x g)
include hg

omit [∀ i,DecidableEq (D i)] in
theorem waitCount (hl : Ready m x l) (hd : Ready m x d) :
    Ready m x (fun i => life (g i) (l i) (d i)) := by
  have ht := hg.ask.atValue hd
  apply Ready.length
  apply hl.filter (fun i u => openAt (g i) u.1 (d i))
  intro J j y s u hu _
  exact ((hg.via s).walk hu.proj1 (ht.proj1.via s) (ht.proj2.via s)).neg

omit [∀ i,DecidableEq (D i)] in
theorem values (hl : Ready m x l) :
    CanCall m x (fun i => rating (g i) (l i)) := by
  intro J j y s a ha
  have h₁ := (waitCount (hg.via s) (hl.via s) ha).zip ha
  apply Ready.card
  apply (hg.names.via s).keep
  intro L k z t b hb _
  have h₂ := (waitCount (hg.via (s.comp t)) (hl.via (s.comp t)) hb).zip hb
  exact h₂.use.lex (h₁.via t).use

end
end R65.Public.Cost
