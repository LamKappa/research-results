import RP.SF165.Rate.Limits

/-! Independent kernel reductions for the six unordered pairs. Splitting a
closed reduction avoids holding intermediate arithmetic for the whole leaf. -/
namespace R65.Rate.Fast

structure Evidence (k : Kind) (p : Patch) (L : Three Limits) (c : Cell) : Prop where
  inputs : PatchOK k p c.low ∧ ∀ i, BankOK k (c.price i)
  xx : pairChecks k p L c (0,0) = true
  xy : pairChecks k p L c (0,1) = true
  xz : pairChecks k p L c (0,2) = true
  yy : pairChecks k p L c (1,1) = true
  yz : pairChecks k p L c (1,2) = true
  zz : pairChecks k p L c (2,2) = true

theorem Evidence.sound {k : Kind} {p : Patch} {L : Three Limits} {c : Cell}
    (E : Evidence k p L c) (h : ∀ i, (L i).OK k (p i) (minimum p)) :
    c.OK k p := by
  apply local_sound h
  rw [localCheck,Bool.and_eq_true]
  refine ⟨decide_eq_true E.inputs,?_⟩
  simp only [checks,List.all_cons,List.all_nil,E.xx,E.xy,E.xz,E.yy,E.yz,E.zz,Bool.and_self]

end R65.Rate.Fast
