import RP.SF165.Rate.TimeAction

/-! The actual runtime coordinates required by the common response oracle,
with the same program working at both scales of the five-stack model. -/
namespace Tempo.Joint
open QCode R65.Rate

variable {I : Type} {m : I → Scale} {x : I → Word}
    {pr miss : I → Bool} {s f p q : I → ℚ}

structure RateReady (m : I → Scale) (x : I → Word) (A : Atlas) (pr : I → Bool)
    (s f : I → ℚ) (miss : I → Bool) (p q : I → ℚ) (j : Index) : Prop where
  v : Ready m x (fun i => (A.action (pr i) (s i) (f i) (miss i) j).v)
  vt : Ready m x (fun i => (A.action (pr i) (s i) (f i) (miss i) j).vt)
  K : Ready m x (fun i => (A.action (pr i) (s i) (f i) (miss i) j).K)
  D : Ready m x (fun i => (A.action (pr i) (s i) (f i) (miss i) j).D)
  N : Ready m x (fun i => (A.action (pr i) (s i) (f i) (miss i) j).N)
  weight : Ready m x (fun i => prob (p i) (q i) j)

theorem Ready.rate (A : Atlas) (hp : Ready m x pr)
    (hs : Ready m x s) (hf : Ready m x f) (hn : Ready m x miss)
    (ha : Ready m x p) (hb : Ready m x q) (j : Index) :
    RateReady m x A pr s f miss p q j :=
  ⟨Ready.rateV A hp hs hf hn j,Ready.rateT A hp hs hf hn j,
    Ready.rateK A hp hs hf hn j,Ready.rateD A hp hs hf hn j,
    Ready.rateN A hp hs hf hn j,Ready.rateProb ha hb j⟩

end Tempo.Joint
