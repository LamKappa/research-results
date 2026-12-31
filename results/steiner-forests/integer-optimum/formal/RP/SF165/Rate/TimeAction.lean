import RP.SF165.Rate.TimeTree

namespace Tempo.Joint
open QCode R65.Rate
variable {I : Type} {m : I → Scale} {x : I → Word} {pr miss : I → Bool} {s f : I → ℚ}

theorem Ready.rateField (A : Atlas) (hp : Ready m x pr)
    (hs : Ready m x s) (hf : Ready m x f) (hn : Ready m x miss)
    (j : Index) {g : Body → ℚ} (hg : Slot g) :
    Ready m x (fun i => g (A.action (pr i) (s i) (f i) (miss i) j).toBody) := by
  have test (z : ℚ) : Judge m x (fun i => s i < z) :=
    ((Ready.fixed _ _ z).ratLe hs).neg.iff (fun _ => not_le)
  have choose (k : Kind) := Ready.rateBank A k hs hf hn j hg
  have select (k l : Kind) := (hp.eq (Ready.fixed _ _ true)).ite (choose k) (choose l)
  exact ((test R65.Cfg.r).ite (select .priority .ordinary)
    ((test R65.Cfg.R).ite (select .highPri .high) (select .capPri .capOrd))).change
      fun i => by
        unfold Atlas.action classify row
        split_ifs <;> rfl

theorem Ready.rateV (A : Atlas) (hp : Ready m x pr)
    (hs : Ready m x s) (hf : Ready m x f) (hn : Ready m x miss) (j : Index) :
    Ready m x (fun i => (A.action (pr i) (s i) (f i) (miss i) j).v) :=
  Ready.rateField A hp hs hf hn j (g := Body.v) (fun _ _ => rfl)

theorem Ready.rateT (A : Atlas) (hp : Ready m x pr)
    (hs : Ready m x s) (hf : Ready m x f) (hn : Ready m x miss) (j : Index) :
    Ready m x (fun i => (A.action (pr i) (s i) (f i) (miss i) j).vt) :=
  Ready.rateField A hp hs hf hn j (g := Body.vt) (fun _ _ => rfl)

theorem Ready.rateK (A : Atlas) (hp : Ready m x pr)
    (hs : Ready m x s) (hf : Ready m x f) (hn : Ready m x miss) (j : Index) :
    Ready m x (fun i => (A.action (pr i) (s i) (f i) (miss i) j).K) :=
  Ready.rateField A hp hs hf hn j (g := Body.K) (fun _ _ => rfl)

theorem Ready.rateD (A : Atlas) (hp : Ready m x pr)
    (hs : Ready m x s) (hf : Ready m x f) (hn : Ready m x miss) (j : Index) :
    Ready m x (fun i => (A.action (pr i) (s i) (f i) (miss i) j).D) :=
  Ready.rateField A hp hs hf hn j (g := Body.D) (fun _ _ => rfl)

theorem Ready.rateN (A : Atlas) (hp : Ready m x pr)
    (hs : Ready m x s) (hf : Ready m x f) (hn : Ready m x miss) (j : Index) :
    Ready m x (fun i => (A.action (pr i) (s i) (f i) (miss i) j).N) :=
  Ready.rateField A hp hs hf hn j (g := Body.N) (fun _ _ => rfl)

end Tempo.Joint
