import BOne.Paid
import BOne.BankRun

/-! Sequential composition of paid arrays. The auxiliary instance
at static address zero below extracts only the unconditional extent
and magnitude inequalities. They have no machine-state premise.
The execution part uses join with the actual disjoint base supplied
by the caller. -/
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace BOne.Arrays
open Word3 Word3.Ram
variable {X A B : Type} {r s k : ℕ} {C : Context X}
    {N M S T W L a b V : X → ℕ}
    {f : (x : X) → Fin (M x) → ℤ} {g : (x : X) → Fin (N x) → ℤ}
    {ea : A ≃ Fin r} {eb : B ≃ Fin s}
    {u : (x : X) → (Fin (a x) → A) → ℤ}
    {v : (x : X) → (Fin (a x) → A) → (Fin (b x) → B) → ℤ}

theorem Paid.use (h : Paid C S T f) (hw : NatFast C W)
    (next : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      Fill.Local E (M ∘ π) (fun y => f (π y)) →
      Paid E (W ∘ π) (L ∘ π) (M:=N ∘ π) (fun y => g (π y))) :
    Paid C (fun x => W x+S x) (fun x => T x+L x) g := by
  have sizes := next (forget C (fun _ => 0) f) (from_hold h.word (.const C 0))
  refine ⟨fun _ => (sizes.large _).trans (Nat.le_add_right ..),sizes.word,?_⟩
  refine join (W:=W) (L:=L) (U:=N) h.code h.word h.large hw ?_
  intro Y E π e t
  exact (next e t).code

theorem Made.use (h : Made C ea a S T u) (hr : 0 < r) (w : Width C a) (hw : NatFast C W)
    (next : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      Access E (a ∘ π) (fun y => u (π y)) →
      Paid E (W ∘ π) (L ∘ π) (M:=N ∘ π) (fun y => g (π y))) :
    Paid C (fun x => W x+S x) (fun x => T x+L x) g := by
  have p : Paid C S T (grid ea u) := ⟨h.large,h.word.grid ea,h.code⟩
  refine p.use (W:=W) (L:=L) hw ?_
  intro Y E π e t
  exact next e (access (v:=fun y => u (π y)) ea hr (w.pull e) t)

theorem Bank.use (h : Bank C ea eb a b V k v) (hr : 0 < r) (hs : 0 < s)
    (w : Width C a) (l : Width C b) (hw : NatFast C W)
    (next : ∀ ⦃Y : Type⦄ ⦃E : Context Y⦄ ⦃π : Y → X⦄, Embeds E C π →
      BiRead E (a ∘ π) (b ∘ π) (fun y => v (π y)) →
      Paid E (W ∘ π) (L ∘ π) (M:=N ∘ π) (fun y => g (π y))) :
    Paid C (fun x => W x+panel k r a V x) (fun x => span r a V x+L x) g := by
  have bound (x : X) : r^a x * s^b x ≤ panel k r a V x :=
    (Nat.mul_le_mul_left _ (h.fits x)).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have p : Paid C (panel k r a V) (span r a V) (flatten (rowGrid ea eb v)) :=
    ⟨bound,h.small.flat,h.code⟩
  refine p.use (W:=W) (L:=L) hw ?_
  intro Y E π e u
  refine next e ?_
  intro Z H ρ z i j hi hj
  have m := e.chain z
  have t := u z (fun y => finProdFinEquiv (Numbering.vectors ea _ (i y),Numbering.vectors eb _ (j y)))
    ((hj.pack (l.pull m) hs eb).add ((m.nat (l.capacity s)).mul (hi.pack (w.pull m) hr ea)))
  exact t.change fun _ => by simp only [flatten,rowGrid,Equiv.symm_apply_apply]

end BOne.Arrays
