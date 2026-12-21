import Word3.LinkStream
import Word3.ProbePass

/-! For the physical adapter, the mutable result of a single
run agrees at every valid cell with onePass. All returns, including
rejected extensions, are included in the magnitude and cost bound. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Word3.Probe.Link
open Orbit Orbit.Shifts Finset Ram Trie
open scoped Classical

variable {α G T H A J I Y : Type} {k d j : ℕ}
  [Fintype G] [DecidableEq G] [Fintype T] [Fintype H] [Fintype A] [Fintype J]
  [DecidableEq H] [DecidableEq A] [DecidableEq J] [DecidableEq T]
  [AddCommGroup T] [AddCommGroup J] [AddCommGroup H] [AddCommGroup A]
  {p : ℕ} [Fact p.Prime] [Module (ZMod p) H] [Module (ZMod p) A] [Module (ZMod p) J]
  [Fintype I] [DecidableEq I] [AddCommGroup Y] [DecidableEq Y]
  (b : Block G T H (A × J) A k) (ids : I → Fin b.batches)
  (R : Shifts.Rows I (ell p d) k) (g : Name p d) (t : I → Tag k)
  (L : Lanes α (Direct p d) (Hi I H A) (Band I T J) Y)
  (τ : Origin d)
  [DecidableEq α]
  (r : Codec (Direct p d × Phys.Inter I G))
  (l : Codec (Entry (Direct p d) (Hi I H A) (Band I T J) Y))
  (fa fb : α → ℤ)

open Phys

omit [Fintype T] in
theorem onePass_effect (v : State (Point α p d I H A)) (δ : ℕ) :
    v + (∑ q ∈ returned b ids R g t L τ, effect δ (verify b ids R g t L τ q)
      (out b ids R g t L τ q) (fa q.2.1) (fb q.1.2)) =
      (v.1 + δ * (returned b ids R g t L τ).card,
        onePass b R g L r l fa fb (τ,ids,t) v.2) := by
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.fst_sum,effect,sum_const,smul_eq_mul,Nat.mul_comm]
  · funext x
    simp only [onePass_at,Prod.snd_add,Prod.snd_sum,Pi.add_apply,Finset.sum_apply,tap,←sum_neg_distrib,
      effect,amount,sent]
    congr 1
    apply Finset.sum_congr rfl
    intro q _
    split <;> simp_all

variable {dev : Device} {U V : Spec} {m : Store} {M z f : ℕ}
    {req : ℕ → Request α g} {rhs : ℕ → α}
    {left : ℕ → Ticket α (FreeStrings b.design R g t) g}
    {S : Array (Point α p d I H A)} {P : Store → Prop}

local notation "adapt" => Phys.adapter p b ids R g t

omit [Fintype T] in
theorem run_pass (p0 : Layout dev f U V S) (persist : Stays f S P)
    (tab : Rows U L.right r (offerKey L adapt) rhs)
    (ts : Rows V (tickets L g) l (storedKey L adapt g) left)
    (order : ((List.range M).map req).Perm (requests L g).toList)
    (prep₁ prep₂ check : Code) (d₁ d₂ d₃ δ : ℕ)
    (first : ∀ i < M, Ask P dev f prep₁ d₁ i (r.value (askKey L adapt τ g (req i))))
    (next : ∀ i < M, ∀ j < U.N, rhs j ∈ L.right →
      offerKey L adapt (rhs j) = askKey L adapt τ g (req i) →
      AskPair P dev f prep₂ d₂ i j (l.value (known L adapt τ g (req i,rhs j))))
    (step : ∀ i < M, ∀ j < U.N, rhs j ∈ L.right →
      offerKey L adapt (rhs j) = askKey L adapt τ g (req i) →
      ∀ e < V.N, left e ∈ tickets L g →
      storedKey L adapt g (left e) = known L adapt τ g (req i,rhs j) →
      Extract P dev f S check d₃ i j e δ (verify b ids R g t L τ ((req i,rhs j),left e))
        (out b ids R g t L τ ((req i,rhs j),left e)) (fa (left e).1) (fb (rhs j)))
    (v : State (Point α p d I H A)) (fit : Fits dev.limit m)
    (w : Warm P dev U V m) (held : Held S v m) (h18 : m 18 = M)
    (budget : v.1 + δ * (returned b ids R g t L τ).card ≤ dev.limit) :
    Achieves dev (fullPass prep₁ prep₂ (update check)) m
      (fullTime U V d₁ d₂ (d₃+71) (requests L g).card (hits L adapt τ g).card
        (returned b ids R g t L τ).card)
      fun n => Warm P dev U V n ∧ Held S (v.1 + δ * (returned b ids R g t L τ).card,
        onePass b R g L r l fa fb (τ,ids,t) v.2) n ∧ n 18 = 0 ∧ Fits dev.limit n := by
  have h := read_changes L adapt τ g r l p0 persist tab ts order prep₁ prep₂ d₁ d₂
    first next check d₃ δ (verify b ids R g t L τ) (out b ids R g t L τ)
    fa fb step v fit w held h18 budget
  refine h.imp fun n hn => ⟨hn.1,?_,hn.2.2⟩
  rw [←onePass_effect b ids R g t L τ r l fa fb v δ]
  exact hn.2.1

end Word3.Probe.Link
