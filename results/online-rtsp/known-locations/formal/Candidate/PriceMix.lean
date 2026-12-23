import Candidate.RetainSingle
namespace OnlineRTSP.Advance.Dock
open Network Listing Deterministic
variable {V : Type} [DecidableEq V] {m : Dock V} {a : Decision V} {r r' : V→Rat}
  {tag tag' : V→Bool} {C now : Rat} {g : Enclose.Book} {p : List (V×Rat)}
  {x y i j : V} {pre post route : List V}
variable {s : Record16} {c0 : Cash} {gain : Halves} {act : Action} {q : Point}
  {f0 : Index→Rule} {b0 : Rule} {k k' : Index} {alpha0 : Rat} {forest : Bool} {card : Nat}
  {table0 : List Row} {read0 : Rat} {u0 : Test} {sel : Index → Bool}

theorem spread {g e : Point} {x : Rat} (k : Index)
    (rule : ∀ i, g i=e i+(if i=k then x else 0)) :
    total g=total e+x := by
  have y : g=put e k (e k+x) := by
    funext i
    rw [rule,put];split
    · rename_i v;rw [v]
    · exact Rat.add_zero _
  rw [y,total_put];grind

theorem mix_ledger (s : Record16) (c : Cash) (n : Nat)
    (i : Index) (selected : i.val<n) (w f : Bool) (q : Rat) (tree : Bool) :
    Balanced s c (mixedStyle n i q tree) (mixTest s c w f n i q tree) := by
  have h := mix_item s c i q tree selected
  refine ⟨spread (e:=fun j => if outside n j then s.remain j else 0) i (fun j => (h j).1),?_,?_⟩
  · have k := spread (e:=fun j => if outside n j then 3/2*c.old j else 0)
      (x:=lossAt s c i q tree) (g:=fun j => (billAt s c j (mixedStyle n i q tree j)).loss)
      i (fun j => (h j).2.1)
    rw [sum_hold] at k
    exact k
  · have k := spread (e:=fun j => if inner n j then s.remain j else 0)
      (x:=lossAt s c i q tree-q*s.remain i)
      (g:=fun j => (billAt s c j (mixedStyle n i q tree j)).initial) i (fun j => (h j).2.2)
    rw [k]
    change _=total (fun j => if inner n j then s.remain j else 0)-
      q*s.remain i+lossAt s c i q tree
    grind

theorem Licensed.mix (h : Licensed m r C) (n : Nat) (i : Index) (a : i.val<n)
    (w f : Bool) (q : Rat) (tree : Bool) :
    Totalled m r (.mix w f n i q tree) (m.firstCheck r (.mix w f n i q tree)) :=
  h.redeem (f:=mixedStyle n i q tree) (fun _ => ⟨fun _ _ => rfl,by simp [mixedStyle]⟩)
    (mix_ledger _ _ n i a w f q tree)

end OnlineRTSP.Advance.Dock

