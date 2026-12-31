import RP.SF165.Rate.Chart
import RP.SF165.Rate.Actual

namespace R65.Rate

def Atlas.bank (A : Atlas) (k : Kind) (s f : ℚ) (miss : Bool) : Index → Body :=
  let e := A.lookup k s f
  e.cell.answer k e.weight miss

/-- Defined on all rational inputs. Feasibility and the bill inequalities use
the closed price domains. The actual classifier takes the later kind at a tie. -/
def Atlas.action (A : Atlas) (pr : Bool) (s f : ℚ) (miss : Bool) (j : Index) : Action :=
  row miss (A.bank (classify pr s) s f miss) j

variable {k : Kind} {s f : ℚ} {miss pr : Bool}

def Atlas.profile (A : Atlas) (h : Valid k s f) (miss : Bool) : Profile k s f miss where
  body := A.bank k s f miss
  valid := h
  bounded := by
    obtain ⟨hw,p,hp,_⟩ := A.located h
    exact Cell.bounded hp hw miss
  votes := by
    obtain ⟨hw,p,hp,_⟩ := A.located h
    exact Cell.voted hp hw miss

theorem Atlas.act_eq (A : Atlas) (h : Valid (classify pr s) s f) (j : Index) :
    (A.profile h miss).act j = A.action pr s f miss j := rfl

theorem Atlas.action_bounds (A : Atlas) (h : Valid (classify pr s) s f) (j : Index) :
    (A.action pr s f miss j).bounds (classify pr s) miss :=
  (A.profile h miss).bounded j

theorem Atlas.action_cap (A : Atlas) (h : Valid (classify pr s) s f) (j : Index)
    (he : s = Cfg.R) : (A.action pr s f miss j).v = 0 :=
  (A.profile h miss).at_cap j he

theorem Atlas.action_posterior (A : Atlas) (h : Valid (classify pr s) s f)
    (miss : Bool) {p q : ℚ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ 1) :
    let z := A.action pr s f miss
    (-Cfg.σ) ≤ ∑ j, prob p q j * (p*(z j).K + (1-q)*(z j).D + (q-p)*(z j).N) :=
  posterior_vote (A.profile h miss).votes hp hpq hq

end R65.Rate
