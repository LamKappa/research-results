import Mathlib.Tactic.Abel
import EF.Low

noncomputable section
namespace OBP.EF.Binary.Low
open Multiset

variable {A : Online} {p t H m u : ℝ} {xs : List Item} {k : ℕ}

theorem seeds (act : Obeys A (Tie p)) (ht : 0 ≤ t) (hm : m ≤ H) (hmu : m ≤ u)
    (g : Ready A xs k t) (n : ℕ) (hn : t+n ≤ m) :
    ∃ ys r a b, Ready A ys (k+4*n) (t+n) ∧
      (ys : Bin) = (xs : Bin) + r + (a+b) ∧ Full n r ∧
      Uniform m H (1/1000) (n*667) a ∧ Uniform u H (335/1000) (n*2) b := by
  induction n with
  | zero =>
    refine ⟨xs,0,0,0,?_⟩
    simpa [Uniform,Spans] using (show Ready A xs k t ∧ Full 0 0 from ⟨g,Full.nil⟩)
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have ht' : t+n ≤ m := by linarith
    obtain ⟨ys,r,a,b,onl,eq,f,ua,ub⟩ := ih ht'
    let d := t + (n:ℝ)
    let x := unit d H
    let z := unit d d
    let y := urgent d
    let v := medium d H
    let E := y ::ₘ y ::ₘ y ::ₘ ({z} : Bin)
    have fe : Full 1 E := by
      apply Full.single (t:=d)
      · simp [Covers,E,y,z,urgent,unit]
      norm_num [E,y,z,urgent,unit]
    rw [Nat.cast_succ,← add_assoc,Nat.mul_succ,← Nat.add_assoc,Nat.succ_mul n 667,Nat.succ_mul n 2]
    refine ⟨seed d H ys,r+E,a+replicate 667 x,b+replicate 2 v,?_⟩
    refine ⟨seed_count act (by positivity) (ht'.trans hm) onl,?_,f.add fe,
      ua.join (.repeat ht' le_rfl rfl _),ub.join (.repeat (ht'.trans hmu) le_rfl rfl _)⟩
    change y ::ₘ y ::ₘ v ::ₘ y ::ₘ v ::ₘ z ::ₘ
      ((List.replicate 667 x ++ ys : List Item) : Bin) = _
    rw [← coe_add,coe_replicate,eq,
      show replicate 2 v = v ::ₘ ({v} : Bin) by rw [replicate_succ,replicate_one]]
    simp only [E,← singleton_add,add_assoc,add_comm,add_left_comm]

theorem blocks (hp : p < 249/1000) (act : Obeys A (Tie p)) (hm : 0 ≤ m)
    (hu : u ≤ H) (g : Ready A xs k m) (n : ℕ) (hn : m+n ≤ u)
    {a : Bin} {l : ℕ} (ha : Uniform m H (1/1000) (l+n*89) a) :
    ∃ ys r c b a', Ready A ys (k+4*n) (m+n) ∧
      (ys : Bin)+a = (xs : Bin)+r+(c+b+a') ∧ Full n r ∧
      Uniform u H (320/1000) (n*2) c ∧ Uniform u H (370/1000) (n*2) b ∧
      Uniform m H (1/1000) l a' := by
  induction n generalizing l with
  | zero =>
    refine ⟨xs,0,0,0,a,by simpa,by simp,Full.nil,?_,?_,by simpa using ha⟩
    · simpa using Uniform.zero u H (320/1000)
    simpa using Uniform.zero u H (370/1000)
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have hm' : m+n ≤ u := by linarith
    rw [show l+(n+1)*89 = l+89+n*89 by omega] at ha
    obtain ⟨ys,r,c,b,a',onl,eq,f,uc,ub,ua⟩ := ih hm' ha
    obtain ⟨a'',tins,ea,ua',ut⟩ := uniform_split ua
    let d := m + (n:ℝ)
    let x := small d H
    let z := unit d d
    let y := short d
    let v := big d H
    let w := big d d
    let E := z ::ₘ w ::ₘ y ::ₘ y ::ₘ tins
    have fe : Full 1 E := by
      apply Full.single (t:=d)
      · have hc : Covers tins d := by
          intro a ha
          obtain ⟨h1,h2⟩ := ut.2.1 a ha
          exact ⟨by dsimp [d]; linarith,hm'.trans (hu.trans h2)⟩
        simp [Covers,E,y,z,w,short,unit,big]
        exact hc
      norm_num [E,y,z,w,short,unit,big,ut.volume]
    rw [Nat.cast_succ,← add_assoc,Nat.mul_succ,← Nat.add_assoc,Nat.succ_mul n 2]
    refine ⟨bad d H ys,r+E,c+replicate 2 x,b+replicate 2 v,a'',
      bad_count hp act (by positivity) (hm'.trans hu) onl,?_,f.add fe,
      uc.join (.repeat hm' le_rfl rfl _),ub.join (.repeat hm' le_rfl rfl _),ua'⟩
    change (z ::ₘ w ::ₘ y ::ₘ v ::ₘ y ::ₘ v ::ₘ x ::ₘ x ::ₘ (ys : Bin))+a = _
    rw [ea] at eq
    rw [show replicate 2 v = v ::ₘ ({v} : Bin) by rw [replicate_succ,replicate_one],
      show replicate 2 x = x ::ₘ ({x} : Bin) by rw [replicate_succ,replicate_one]]
    simp only [cons_add,eq]
    simp only [E,← singleton_add]; abel
end OBP.EF.Binary.Low
