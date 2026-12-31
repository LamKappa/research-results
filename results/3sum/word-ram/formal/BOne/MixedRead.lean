import BOne.MixedRank
import Word3.KronAlgebra

/-! Each varying alphabet contributes exactly its own cardinality.
Only the static decoding of a single digit uses a common upper bound. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 640000
namespace BOne.Mixed
open Word3 Word3.Ram Finset
variable {X A : Type} [Fintype A] (F : A → Type) [∀ i, Fintype (F i)]
    {C : Context X} {d k u : X → ℕ} {v : (x : X) → Fin (d x) → A}

def ceiling := (univ.sup fun i => Fintype.card (F i)) + 1

theorem cap (i : A) : Fintype.card (F i) ≤ ceiling F :=
  (le_sup (f:=fun i => Fintype.card (F i)) (mem_univ i)).trans (Nat.le_succ _)

def code (z : Σ a, F a) :=
  (Fintype.equivFin A z.1).val * ceiling F + (Fintype.equivFin _ z.2).val

theorem code_inj : Function.Injective (code F) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  obtain ⟨u,v⟩ := Kron.block_inj ((Fintype.equivFin _ a).isLt.trans_le (cap F i))
    ((Fintype.equivFin _ b).isLt.trans_le (cap F j)) h
  have e : i = j := (Fintype.equivFin A).injective (Fin.ext u)
  subst j
  have f : a = b := (Fintype.equivFin _).injective (Fin.ext v)
  rw [f]

theorem width_read (w : Width C d) (h : Series C v) :
    NatFast C (fun x => width F (v x)) :=
  NatFast.product (f:=fun x j => Fintype.card (F (v x j))) w
    (show 1 ≤ ceiling F from Nat.succ_pos _) (fun _ _ => cap F _)
      fun e i hi => h.get e i hi (fun a => Fintype.card (F a))

theorem base_read (w : Width C d) (h : Series C v) (b : NatFast C k) :
    NatFast C (fun x => base F (v x) (k x)) := by
  refine NatFast.product (f:=fun x j => if j.val < k x then Fintype.card (F (v x j)) else 1) w
    (show 1 ≤ ceiling F from Nat.succ_pos _) ?_ ?_
  · intro x j
    split
    · exact cap F _
    · exact Nat.succ_pos _
  intro Y E π e j hj
  have z : Tests E (fun y => (j y).val < k (π y)) := hj.lt (e.nat b)
  exact NatFast.ite z (h.get e j hj (fun a => Fintype.card (F a))) (.const E 1)

variable [∀ i, Nonempty (F i)]

def pair {d : ℕ} (v : Fin d → A) (f : Family F v) (i : Fin d) : Σ a, F a :=
  ⟨v i,f i⟩

theorem lift (w : Width C d) (h : Series C v) (b : NatFast C u) :
    Series C (N:=d) (fun x => pair F (v x) (read F (v x) (u x))) := by
  constructor
  intro Y E π e j hj
  have addr := h.get e j hj
  have divisor := base_read F (w.pull e) (h.pull e) hj
  have m := ((e.nat b).div divisor).mod (addr (fun a => Fintype.card (F a)))
    (fun _ => Fintype.card_pos)
  have k := ((addr (fun a => (Fintype.equivFin A a).val)).mul (NatFast.const E (ceiling F))).add m
  refine Static.decode (code F) (code_inj F) (k.change ?_)
  intro y
  simp only [code,pair,read]
  exact congrArg (fun q => (Fintype.equivFin A (v (π y) (j y))).val * ceiling F + q)
    (congrArg Fin.val ((Fintype.equivFin (F (v (π y) (j y)))).apply_symm_apply
      ⟨u (π y) / base F (v (π y)) (j y).val % Fintype.card (F (v (π y) (j y))),
        Nat.mod_lt _ Fintype.card_pos⟩)).symm

end BOne.Mixed
