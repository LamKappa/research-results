import RealT4.Inventory

noncomputable section
namespace RealT4.AP
open RealT4.Machine

abbrev Table := (ℕ × ℕ) × Books
abbrev Pick := Table × Query
abbrev Picked := Pick × Saved
def defaultPage : Saved := (0,.empty,.empty)
def baseTable (u K : ℕ) (Q : List Ask) (Y : List Right) (X : List Left) : Table :=
  ((depth u,K),store u K Q Y X)

def pageP : Code Pick Saved :=
  .bind (.seq (.gate (.pair (.fst (.fst L)) (.nat .add (.snd (.snd R)) (.lit 1)))) logP)
    (.seq (.gate (.pair (.pair (.fst (.fst (.fst L))) (.pair R (.snd (.fst L))))
      (.pair (.lit 0) (.pair .empty .empty)))) Machine.Tree.fetchP)

def steer : Code Picked Lookup :=
  .bind (.seq (.gate (.pair
      (.pair (.fst (.fst (.fst L))) (.pair (.fst R) (.fst (.snd R)))) (.snd L))) makeQ)
    (.gate (.pair
      (.pair (.fst (.fst (.fst (.fst L))))
        (.pair (.pair (.fst (.snd L)) (.snd (.fst (.fst (.fst L)))))
          (.snd (.snd (.snd L))))) (.snd R)))

def pickP : Code Pick (List ℤ) :=
  .seq (.bind pageP steer) bucketsP

def gatherP : Code (Shared × Books) (List (List ℤ)) :=
  let z : Gate (Shared × Books) Header := .fst (.fst L)
  .seq (.gate (.pair (.pair (.pair z.fst.fst z.snd.fst) R) (.fst (.snd L)))) (mapP pickP)

def rawAnswer (X : List Left) (Y : List Right) (t : Ask) (u : ℕ) :=
  answer X Y (t.1,t.2,0) u
def outputs (K : ℕ) (X : List Left) (Y : List Right) (Q : List Ask) :=
  Q.map (fun t => (List.range K).map (rawAnswer X Y t))

variable {u K D r : ℕ} {X : List Left} {Y : List Right} {Q : List Ask}
variable {q : Query}

theorem RawOK.qBand (_s : RawOK u K X Y Q) (hq : q ∈ tag Q) :
    Band (bandOf q) (Q.length/bandOf q) Q := by
  have hx := (slot_lt hq).trans_le (count_le _ _)
  exact ⟨Nat.pow_pos (by decide),level_lower (level_upper hx),rfl⟩

theorem RawOK.read_page (s : RawOK u K X Y Q) (hq : q ∈ tag Q) :
    Runs (cap u) pageP (baseTable u K Q Y X,q) (saved u K (bandOf q) Q Y X)
      (120+depth u*160) := by
  have hq₁ := (slot_lt hq).trans_le (count_le _ _)
  have he := level_upper hq₁
  have hm : q.2.2+1 ≤ cap u := hq₁.trans_le (s.ql.trans (fits_lim u))
  have hi := he.le.trans ((levels_bound s.ql).trans (fits_u u))
  have c := layout u
  apply Runs.bind (y:=(q.2.2+1).log2) (a:=40+depth u*60) (b:=75+depth u*100)
  · apply Runs.seq (y:=(depth u,q.2.2+1)) (a:=25) (b:=12+depth u*60)
    · refine .gate rfl ?_ (by decide)
      simp only [Gate.safe, Gate.val,Arith.act,true_and]
      exact ⟨le_trans (by decide) c.two,hm⟩
    · exact logP_runs c.two c.depth hm (hm.trans_lt c.full)
    · omega
  · apply Runs.seq (y:=((depth u,(q.2.2+1).log2,store u K Q Y X),defaultPage))
      (a:=33) (b:=40+depth u*100)
    · exact .gate rfl (by simp [Gate.safe]) (by decide)
    · have hp := Machine.Tree.fetchP_runs (store u K Q Y X) defaultPage c.two c.depth hi
      rw [s.page defaultPage he] at hp
      exact hp
    · omega
  · omega

def aimed (u K D r : ℕ) (Q : List Ask) (Y : List Right) (X : List Left) (q : Query) :
    Lookup :=
  ((depth u,(D,K),disk u K D r Q Y X),codedQ D r (names D Q) q)

theorem RawOK.route (s : RawOK u K X Y Q) (hq : q ∈ tag Q) (g : Band D r Q)
    (hit : inBand D q = true) :
    Runs (cap u) steer ((baseTable u K Q Y X,q),saved u K D Q Y X)
      (aimed u K D r Q Y X q) (225+depth u*100) := by
  obtain ⟨y,hy,he⟩ := s.make_q g q hq
  rw [he hit] at hy
  apply Runs.bind (y:=(inBand D q,codedQ D r (names D Q) q)) (a:=180+depth u*100) (b:=42)
  · apply Runs.seq (y:=(book u D r Q,q)) (a:=29) (b:=150+depth u*100)
    · refine .gate ?_ (by simp [Gate.safe]) (by decide)
      unfold saved
      rw [← g.rows];rfl
    · exact hy
    · omega
  · refine .gate ?_ (by simp [Gate.safe]) (by decide)
    unfold saved
    rw [← g.rows];rfl
  · omega

theorem RawOK.answer_one (s : RawOK u K X Y Q) (hq : q ∈ tag Q) (g : Band D r Q)
    (hit : inBand D q = true) :
    Runs (cap u) bucketsP (aimed u K D r Q Y X q)
      ((List.range K).map (rawAnswer X Y (bare q))) (rowCost (depth u) K) := by
  have he := (s.ready g).buckets_runs (s.ku.trans (fits_lim _))
    (q_mem.mpr ⟨q,hq,hit,rfl⟩)
  have hv : answer (bandX D r Q X) Y (codedQ D r (names D Q) q) =
      rawAnswer X Y (bare q) := funext (fun i => g.answer X Y hq hit i)
  rw [hv] at he
  exact he

def pickCost (h K : ℕ) := 350+h*260+rowCost h K
def gatherCost (h K q : ℕ) := 75+q*(pickCost h K+32)

theorem RawOK.pick (s : RawOK u K X Y Q) (hq : q ∈ tag Q) :
    Runs (cap u) pickP (baseTable u K Q Y X,q)
      ((List.range K).map (rawAnswer X Y (bare q))) (pickCost (depth u) K) := by
  have g := s.qBand hq
  have ha := Runs.bind (s.read_page hq) (s.route hq g (band_hit q)) le_rfl
  exact .seq ha (s.answer_one hq g (band_hit q)) (by unfold pickCost;omega)

theorem RawOK.gather (s : RawOK u K X Y Q) (δ : ℝ) :
    Runs (cap u) gatherP (shared u K δ Q Y X,store u K Q Y X) (outputs K X Y Q)
      (gatherCost (depth u) K Q.length) := by
  let reply := fun (t : Ask) => (List.range K).map (rawAnswer X Y t)
  have hv := map_runs (f:=reply ∘ bare) (tag Q) (fun _ he => s.pick he)
  rw [← List.map_map,tag_forget,tag_length] at hv
  exact .seq (.gate rfl (by simp [Gate.safe]) (by decide : _ ≤ 53)) hv (by unfold gatherCost;omega)

end RealT4.AP
