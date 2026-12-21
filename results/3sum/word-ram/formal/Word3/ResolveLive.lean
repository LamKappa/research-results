import Word3.ResolveSummary

/-! Logical high-label and low-label sweeps for one carry. Exactly one
    positive high cell is selected before looking up low labels. -/
set_option autoImplicit false
namespace Word3.Resolve
open Word3.Ram Carry Accounting Labels Witness Readback

variable {x : Instance} {p d h l b off n κ g : ℕ} [NeZero p]

abbrev Tags (p h l : ℕ) := Labels.Tags (Rank.Dig p h) (Rank.Dig p l)

def label (p h : ℕ) [NeZero p] (i : Fin (p^h)) := (Numbering.labels p h).symm i

def tallies (x : Instance) (b off : ℕ) (q : Pattern d) (j : Fin x.c)
    (T : Tags p h l) (i : Fin (p^h)) :=
  tally x b off (x.C j) q (Labels.live x T (x.C j) (label p h i))

def positiveIndex {n : ℕ} (f : Fin n → ℤ × ℤ) (i : Fin n) : Option (Fin n) :=
  if 0 < (f i).1 then some i else none

def best (x : Instance) (b off : ℕ) (q : Pattern d) (j : Fin x.c) (T : Tags p h l) :=
  first (positiveIndex (tallies x b off q j T))

def inspect (x : Instance) (b off : ℕ) (q : Pattern d) (j : Fin x.c)
    (T : Tags p h l) (i : Option (Fin (p^h))) (u : Fin (p^l)) : Option Pair :=
  i.bind (fun a => trial (build x T) (T.target (x.C j)) (label p h a) b off
    (x.C j) q (label p l u))

def recover (x : Instance) (b off : ℕ) (q : Pattern d) (j : Fin x.c) (T : Tags p h l) :=
  first (inspect x b off q j T (best x b off q j T))

def highPart (x : Instance) (b off : ℕ) (q : Pattern d) (j : Fin x.c) (T : Tags p h l) :
    Summary :=
  ⟨∑ i, tallies x b off q j T i, (recover x b off q j T).map (Select.getRef x)⟩

variable {q : Pattern d} {j : Fin x.c} {T : Tags p h l}

theorem nonnegative_high (i : Fin (p^h)) :
    0 ≤ (tallies x b off q j T i).1 := by
  have hs := Readback.sub x T (x.C j) (some (some (label p h i)))
  apply Finset.sum_nonneg
  intro r hr
  split
  · exact (count_pos (hs hr)).le
  · exact le_rfl

theorem best_pos :
    (best x b off q j T).isSome = true ↔ 0 < (highPart x b off q j T).total.1 := by
  simp only [best,highPart,Prod.fst_sum,first_some]
  rw [positive_sum (fun i => nonnegative_high (T:=T) i)]
  apply exists_congr
  intro i
  simp [positiveIndex]

theorem recovered {r : Pair} (h : recover x b off q j T = some r) :
    Witness.Valid x b off (x.C j) q r := by
  obtain ⟨i,hi⟩ := first_sound h
  unfold inspect at hi
  cases e : best x b off q j T with
  | none => simp [e] at hi
  | some a =>
    rw [e] at hi
    exact trial_sound (build_lookup _ _) (e:=label p _ a) (u:=label p _ i) hi

theorem recovers :
    (recover x b off q j T).isSome = true ↔ (best x b off q j T).isSome = true := by
  rw [recover,first_some]
  cases e : best x b off q j T with
  | none => simp [inspect]
  | some i =>
    have h := first_sound e
    obtain ⟨a,ha⟩ := h
    unfold positiveIndex at ha
    split at ha
    · rename_i hu
      have hEq := Option.some.inj ha
      subst a
      have hs := Readback.sub x T (x.C j) (some (some (label p _ i)))
      obtain ⟨r,hr,hg⟩ := (accepted_pos hs).mp hu
      have ht := trial_complete (build_lookup x T) (e:=label p _ i) hr hg
      refine iff_of_true ⟨Numbering.labels p l (T.left r.1).2,?_⟩ rfl
      simp only [inspect,Option.bind_some,label,Equiv.symm_apply_apply]
      exact congrArg Option.isSome ht
    · contradiction

theorem original {r : Pair} (hx : Admissible x n κ g) (hb : 0 < b)
    (hs : 4*n^κ < b^(d+1)) (hv : Witness.Valid x b (n^κ) (x.C j) q r) :
    origin x j (Select.getRef x r) := by
  obtain ⟨i,l,h₁,h₂,he⟩ := Witness.to_indices hx hb hs hv
  exact ⟨i,l,he,by simp [Select.getRef,h₁,h₂]⟩

theorem high_sound (hx : Admissible x n κ g) (hb : 0 < b)
    (hs : 4*n^κ < b^(d+1)) : Sound x j (highPart x b (n^κ) q j T) := by
  constructor
  · simp only [highPart,Prod.fst_sum]
    exact Finset.sum_nonneg (fun i _ => nonnegative_high i)
  · rw [highPart,Option.isSome_map]
    exact recovers.trans best_pos
  · intro v h
    obtain ⟨r,hr,rfl⟩ := Option.map_eq_some_iff.mp h
    exact original hx hb hs (recovered hr)

end Word3.Resolve
