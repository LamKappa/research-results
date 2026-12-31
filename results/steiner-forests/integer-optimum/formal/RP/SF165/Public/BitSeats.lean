import RP.SF165.Public.Elected
import RP.SF165.Public.BitNames
import RP.SF167.SyncGraph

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

omit [∀ i,DecidableEq (D i)] [∀ i,DecidableEq (E i)] [∀ i,DecidableEq (V i)] in
theorem rates (hr : CanCall m x r) : CanCall m x (fun i => rank (g i) (r i)) := by
  intro J j y s v hv
  apply Ready.card
  apply (hg.names.via s).keep
  intro L k z t a ha _
  have hh := hr (s.comp t) a ha
  have hn := (hg.names.via (s.comp t)).anyOf
    (fun i b => beside (g (j (k i))) (v (k i)) b ∧ r (j (k i)) (a i) ≤ r (j (k i)) b)
    fun ⦃_ _ _⦄ u b hb _ =>
      let eb := hg.ask ((s.comp t).comp u) _ hb
      let ev := (hv.via t).via u
      ((ev.eq eb.proj1).or (ev.eq eb.proj2)).and ((hh.via u).natLe (hr ((s.comp t).comp u) _ hb))
  exact hn.iff fun _ => by simp

omit [∀ i,DecidableEq (D i)] in
theorem seats (hr : CanCall m x r) (hp : Ready m x P) :
    Ready m x (fun i => elected (g i) (r i) (P i)) := by
  have hk := rates hg hr
  apply hg.points.keep
  intro J j y s v hv _
  refine ((hg.via s).pending (hp.via s) hv).and ?_
  have hv' := hk s _ hv
  have hn := (hg.points.via s).forAll
    (fun i w => ¬(g (j i)).walk (P (j i)) (v i) w ∨
      rank (g (j i)) (r (j i)) w ≤ rank (g (j i)) (r (j i)) (v i))
    fun {_ _ _} t w hw _ =>
      ((hg.via (s.comp t)).walk (hp.via (s.comp t)) (hv.via t) hw).neg.or
        ((hk (s.comp t) _ hw).natLe (hv'.via t))
  exact hn.iff fun _ => by simp [imp_iff_not_or]

omit [∀ i,DecidableEq (D i)] in
theorem credits (hr : CanCall m x r) (hl : Ready m x l) :
    CanCall m x (fun i => gift (g i) (r i) (l i)) := by
  intro J j y s v hv
  apply Ready.sum
  apply (hl.via s).map
  intro L k z t u hu _
  have h₀ := seats (hg.via (s.comp t)) (hr.via (s.comp t)) hu.proj1
  exact ((hv.via t).setMem h₀).ite ((Ready.fixed _ _ (2:ℚ)).mul hu.proj2.proj2.proj2)
    (Ready.fixed _ _ (0:ℚ))

end
end R65.Public.Cost
