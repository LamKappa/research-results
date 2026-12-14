import ST.Exchange
/-! The choice of restorations is sequential. The accounting always sees
the original retained set. A mode may be any member of a finite family. -/
namespace ST
open KSum Physical
variable {V I M : Type} [DecidableEq I] [DecidableEq M]
    {G : Network V I} {S F J : Finset I} {U : Finset V}

structure Triple (I : Type) where
  a : I
  c : I
  e : I

def Triple.support (p : Triple I) : Finset I := {p.a,p.c,p.e}

structure Eligible (G : Network V I) (S F : Finset I) (p : Triple I) : Prop where
  active : p.a ∈ F
  left : p.c ∈ S
  right : p.e ∈ S
  retireLeft : p.c ∉ F
  retireRight : p.e ∉ F
  distinct : p.c ≠ p.e
  atLeft : (G.ends p.a).1 = (G.ends p.c).1
  atRight : (G.ends p.a).2 = (G.ends p.e).1

def Replaced (p : Triple I) (X : Finset I) : Prop :=
  p.a ∉ X ∧ ((p.c ∈ X ∧ p.e ∉ X) ∨ (p.c ∉ X ∧ p.e ∈ X))

def Silent (p : Triple I) (X Y : Finset I) : Prop :=
  ∀ i, i ∉ p.support → (i ∈ X ↔ i ∈ Y)

theorem single (orig : Forest G S) (diff : Disjoint S J)
    (cover : ∀ j ∈ J, (G.ends j).1 ∈ U ∧ (G.ends j).2 ∈ U)
    (conn : spans G J U) (h : Join G S J F)
    {p : Triple I} (ok : Eligible G S F p) :
    ∃ X, Join G S J X ∧ Replaced p X ∧ Silent p X F := by
  have ac : p.a ≠ p.c := fun e => ok.retireLeft (e ▸ ok.active)
  have ae : p.a ≠ p.e := fun e => ok.retireRight (e ▸ ok.active)
  have aux (i : I) (out : i ∉ p.support) : i ≠ p.a ∧ i ≠ p.c ∧ i ≠ p.e := by
    simpa [Triple.support] using out
  rcases switch orig diff cover conn h ok.active ok.left ok.right ok.retireLeft ok.retireRight
    ok.atLeft ok.atRight with yes | yes
  · refine ⟨_,yes,?_,?_⟩
    · simp [Replaced,ac,ok.distinct.symm,ok.retireRight]
    · intro i out
      simp [(aux i out).1,(aux i out).2.1]
  · refine ⟨_,yes,?_,?_⟩
    · simp [Replaced,ae,ok.distinct,ok.retireLeft]
    · intro i out
      simp [(aux i out).1,(aux i out).2.2]

theorem batch (orig : Forest G S) (diff : Disjoint S J)
    (cover : ∀ j ∈ J, (G.ends j).1 ∈ U ∧ (G.ends j).2 ∈ U)
    (conn : spans G J U) (h : Join G S J F)
    (t : M → Triple I) (A : Finset M)
    (ok : ∀ m ∈ A, Eligible G S F (t m))
    (sep : ∀ m ∈ A, ∀ n ∈ A, m ≠ n → Disjoint (t m).support (t n).support) :
    ∃ X, Join G S J X ∧ (∀ m ∈ A, Replaced (t m) X) ∧
      ∀ i, (∀ m ∈ A, i ∉ (t m).support) → (i ∈ X ↔ i ∈ F) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨_, h, by simp, fun _ _ => Iff.rfl⟩
  | @insert m A hm ih =>
    have ins := Finset.subset_insert m A
    have mem := Finset.mem_insert_self m A
    obtain ⟨Y,jY,done,untouched⟩ := ih (fun n hn => ok n (ins hn))
      (fun n hn l hl => sep n (ins hn) l (ins hl))
    have dis (n) (hn : n ∈ A) := sep m mem n (ins hn) (fun e => hm (e ▸ hn))
    have same (i) (hi : i ∈ (t m).support) : i ∈ Y ↔ i ∈ F :=
      untouched i (fun n hn => Finset.disjoint_left.mp (dis n hn) hi)
    have e := ok m mem
    have ey : Eligible G S Y (t m) :=
      { e with
        active := (same _ (by simp [Triple.support])).mpr e.active
        retireLeft := fun h => e.retireLeft ((same _ (by simp [Triple.support])).mp h)
        retireRight := fun h => e.retireRight ((same _ (by simp [Triple.support])).mp h) }
    obtain ⟨X,jX,sw,clean⟩ := single orig diff cover conn jY ey
    refine ⟨X,jX,?_,?_⟩
    · intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hn
      · exact sw
      have prev (i) (hi : i ∈ (t n).support) : i ∈ X ↔ i ∈ Y :=
        clean i (Finset.disjoint_right.mp (dis n hn) hi)
      unfold Replaced
      rw [prev (t n).a (by simp [Triple.support]),prev (t n).c (by simp [Triple.support]),
        prev (t n).e (by simp [Triple.support])]
      exact done n hn
    · intro i hi
      exact (clean i (hi m mem)).trans (untouched i (fun n hn => hi n (ins hn)))
end ST
