import RealT4.Batch

noncomputable section
namespace RealT4.AP
open RealT4.Machine

def levels (q : ℕ) := if q=0 then 0 else bits q

def levelP : Code WordArg (List ℕ) :=
  .seq (.bind logP (.gate (.branch (.eqn (.snd L) (.lit 0)) (.lit 0)
    (.nat .add R (.lit 1))))) rangeP

def subP : Code (Shared × ℕ) Saved :=
  .seq (.bind (.seq (.gate R) powerP) (.gate (.pair (.fst L) R))) build

def batchP : Code Shared (List Saved) :=
  let z : Gate Shared Header := .fst L
  .bind (.seq (.gate (.pair z.fst.fst (.snd L))) levelP) (mapP subP)

def inventoryP : Code Shared Books :=
  .bind batchP (.seq (.gate (.pair (.fst (.fst (.fst (.fst L)))) R)) indexP)

def pages (u K : ℕ) (Q : List Ask) (Y : List Right) (X : List Left) :=
  (List.range (levels Q.length)).map (fun i => saved u K (2^i) Q Y X)
def store (u K : ℕ) (Q : List Ask) (Y : List Right) (X : List Left) :=
  indexed (depth u) (pages u K Q Y X)

theorem levels_bound {u q : ℕ} (hq : q ≤ lim u) : levels q ≤ u+1 := by
  have h := bits_mono hq
  have h₁ : bits (lim u) ≤ u+1 := by
    have he : lim u < 2^(u+1) :=
      Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
    exact (Nat.log2_lt (lim_pos u).ne').mpr he
  unfold levels;split <;>omega

theorem level_lower {q i : ℕ} (hi : i < levels q) : 2^i ≤ q := by
  unfold levels at hi
  split at hi
  · omega
  · rename_i hq
    exact (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ hi)).trans
      (Nat.log2_self_le hq)

theorem level_upper {q i : ℕ} (hi : i < q) : (i+1).log2 < levels q := by
  have hq : q≠0 := by omega
  rw [levels,ite_eq_right hq]
  exact bits_mono hi

theorem levels_runs {u q : ℕ} (hq : q ≤ lim u) :
    Runs (cap u) levelP (depth u,q) (List.range (levels q)) (50+depth u*90) := by
  have hc := layout u
  have hl : levels q ≤ depth u := (levels_bound hq).trans (by unfold depth; omega)
  have hm := hq.trans (fits_lim _)
  apply Runs.seq (y:=levels q) (a:=30+depth u*60) (b:=15+22*levels q)
  · apply Runs.bind (y:=q.log2) (a:=12+depth u*60) (b:=16)
    · exact logP_runs hc.two hc.depth hm (hm.trans_lt hc.full)
    · refine .gate ?_ ?_ (by decide)
      · change (if decide (q=0) then 0 else q.log2+1) = levels q
        simp [levels,bits]
      · have h₁ : 1 ≤ cap u := le_trans (by decide) hc.two
        have h₂ : q.log2.add 1 ≤ cap u :=
          (bits_mono hq).trans (by
            apply Nat.le_trans _ (fits_u u)
            exact (Nat.log2_lt (lim_pos u).ne').mpr
              (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
        simp only [Gate.safe,Gate.val,Arith.act,h₁,h₂,Nat.zero_le,true_and,ite_self]
    · omega
  · exact range_runs (hl.trans hc.depth)
  · omega

variable {u K : ℕ} {X : List Left} {Y : List Right} {Q : List Ask}

def singleCost (u x y q K : ℕ) := 30+depth u*10+buildCost u x y q K
def manyCost (u x y q K : ℕ) :=
  100+depth u*90+(u+1)*(singleCost u x y q K+32)
def inventoryCost (u x y q K : ℕ) :=
  manyCost u x y q K+50+(u+1)*(85+depth u*160)

theorem RawOK.single (s : RawOK u K X Y Q) {δ : ℝ} (hδ : 0 < δ)
    {i : ℕ} (hi : i < levels Q.length) :
    Runs (cap u) subP (shared u K δ Q Y X,i) (saved u K (2^i) Q Y X)
      (singleCost u X.length Y.length Q.length K) := by
  have hd := level_lower hi
  have hb : Band (2^i) (Q.length/(2^i)) Q := ⟨by positivity,hd,rfl⟩
  have hw := (hd.trans s.ql).trans (fits_lim _)
  have he : i ≤ depth u := hi.le.trans ((levels_bound s.ql).trans (by unfold depth;omega))
  apply Runs.seq (y:=(shared u K δ Q Y X,2^i)) (a:=24+depth u*10)
    (b:=buildCost u X.length Y.length Q.length K)
  · apply Runs.bind (y:=2^i) (a:=8+i*10) (b:=10)
    · exact .seq (.gate rfl (by simp [Gate.safe]) (le_refl 2))
        (powerP_runs (k:=i) (he.trans (layout _).depth) hw) (by omega)
    · exact .gate rfl (by simp [Gate.safe]) (by decide)
    · omega
  · exact s.build hb hδ
  · unfold singleCost;omega

theorem RawOK.batch (s : RawOK u K X Y Q) {δ : ℝ} (hδ : 0 < δ) :
    Runs (cap u) batchP (shared u K δ Q Y X) (pages u K Q Y X)
      (manyCost u X.length Y.length Q.length K) := by
  let N := singleCost u X.length Y.length Q.length K
  apply Runs.bind (y:=List.range (levels Q.length)) (a:=70+depth u*90)
    (b:=20+(List.range (levels Q.length)).length*(N+32))
  · exact .seq (.gate rfl (by simp [Gate.safe]) (by decide : _ ≤ 19)) (levels_runs s.ql) (by omega)
  · exact map_runs (f:=fun i => saved u K (2^i) Q Y X) _
      (fun _ hi => s.single hδ (List.mem_range.mp hi))
  · rw [List.length_range]
    have := Nat.mul_le_mul_right (N+32) (levels_bound s.ql)
    unfold manyCost
    dsimp [N] at *
    omega

theorem pages_len (u K : ℕ) (Q : List Ask) (Y : List Right) (X : List Left) :
    (pages u K Q Y X).length = levels Q.length := by simp [pages]

theorem RawOK.inventory (s : RawOK u K X Y Q) {δ : ℝ} (hδ : 0 < δ) :
    Runs (cap u) inventoryP (shared u K δ Q Y X) (store u K Q Y X)
      (inventoryCost u X.length Y.length Q.length K) := by
  have hv := levels_bound s.ql
  have hl := (pages_len u K Q Y X).le.trans hv
  apply Runs.bind (y:=pages u K Q Y X) (a:=manyCost u X.length Y.length Q.length K)
    (b:=45+(u+1)*(85+depth u*160))
  · exact s.batch hδ
  · have he := index_runs (layout u) _ (hl.trans (fits_u _))
    refine .seq (.gate rfl (by simp [Gate.safe]) (by decide : _ ≤ 20)) he ?_
    have := Nat.mul_le_mul_right (85+depth u*160) hl
    omega
  · unfold inventoryCost;omega

theorem RawOK.page (s : RawOK u K X Y Q) (d : Saved) {i : ℕ} (hi : i < levels Q.length) :
    Machine.Tree.fetch (depth u) i (store u K Q Y X) d = saved u K (2^i) Q Y X := by
  have he := pages_len u K Q Y X
  unfold store
  rw [indexed_at _ _ (((he.le.trans (levels_bound s.ql)).trans (fits_u u)).trans
    (layout u).full.le) (hi.trans_eq he.symm)]
  simp [pages]

end RealT4.AP
