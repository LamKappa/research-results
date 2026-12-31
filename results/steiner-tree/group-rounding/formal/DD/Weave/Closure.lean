import DD.Weave.Exit
import DD.Reduce.Induction
namespace DD.Weave
open Clock Price Finset KSum Twig Early Budget Reduce
noncomputable section
variable {V ι : Type} [DecidableEq V]
  {A : World V ι} {t : BTree V} {R w b : ℝ} {v : V}
  {C : Budgeting V}

def relief (R : ℝ) (t : BTree V) (w : ℝ) (v : V) (b : ℝ) (S : Finset V) :=
  (quote S t w).paid + closeCost t w v b S - due R t w v b S

theorem rescue (h : A.Region t) (hw : 0 ≤ w) (R b : ℝ) (v : V) :
    0 ≤ A.first (relief R t w v b) := by
  rw [←map_zero A.first]
  exact A.day_le fun S _ => sub_nonneg.mpr (exit_at h hw b R v S)

theorem identity (h : A.Region t) (hw : 0 ≤ w) (hv : v ∈ A.U) (R b : ℝ) :
    A.first (due R t w v b) ≤ charged A t w + outside t w b -
      A.first (relief R t w v b) := by
  unfold relief
  rw [Lin.sub,Lin.add,charged]
  linarith only [early_exit h hv hw b]

theorem scale_le (h : A.Region t) (hw : 0 ≤ w) (hb : 0 ≤ b) (hv : v ∈ A.U)
    (sz : t.cost+w+b < R) (back : Backed A R C) (W : Blend A) :
    value A.J A.G A.x (due R t w v b) A.U +
      W.val (fun ξ => decideAt A C ξ t w b) + A.first (relief R t w v b) ≤
    23/18 * (t.cost+w) + outside t w b + b*A.load t := by
  have size : t.cost ≤ R := by linarith
  have z : due R t w v b ∅ = 0 := by
    have e := none_missing (U:=∅) (R:=R) ((cost_nonneg h.legal).trans size) h.legal (by simp)
    exact le_antisymm ((min_le_left ..).trans_eq e)
      (out_nn ((lawful ((cost_nonneg h.legal).trans size) h.legal).edge hw) (charge_pos _ _ hb))
  rw [A.phase z]
  have k := Late.final_bill h size hw hb v
  have f := control W back h hw size b
  rw [leaves] at f
  linarith only [identity h hw hv R b,k,f,dropRet h hw]

def marginCost (t : BTree V) (w : ℝ) := (t.cost+w)/100000000000

def Sufficient (A : World V ι) (R : ℝ) (t : BTree V) (w : ℝ)
    (v : V) (b : ℝ) (C : Budgeting V) :=
  ∀ ξ, InBand ξ →
    marginCost t w + outside t w b + b*mass A t ξ ≤
      decideAt A C ξ t w b + A.first (relief R t w v b)

theorem close (h : A.Region t) (hw : 0 ≤ w) (hb : 0 ≤ b) (hv : v ∈ A.U)
    (sz : t.cost+w+b < R) (back : Backed A R C) (ok : Sufficient A R t w v b C) :
    Account A.J A.G A.x A.U R t w v b := by
  obtain ⟨W⟩ := blend A
  have m := W.le _ _ ok
  rw [Lin.add,W.fixed,Lin.mul,W.mass_eq h,Lin.add,W.fixed] at m
  have k := scale_le h hw hb hv sz back W
  unfold marginCost at m
  rw [Account,beta]
  linarith only [m,k]

def Target : Prop :=
  ∀ {V ι : Type} [DecidableEq V] (A : World V ι) (R : ℝ)
    (t : BTree V), A.Region t → Inner t →
      ∀ w : ℝ, 0 ≤ w → ∀ v ∈ A.U, ∀ b, 0 ≤ b → 10*b ≤ 3*(w+t.near) →
      t.cost+w+b < R → ∃ C, Backed A R C ∧ Sufficient A R t w v b C

set_option maxHeartbeats 1200000 in
theorem reduced (p : Target) : Reduce.Reduced := by
  intro V ι _ J G x U R rates t nd sub nt sorted normal child w hw v hv b hb small sz
  let W : World V ι := ⟨J,G,x,U,rates⟩
  have h : W.Region t := ⟨nt,sorted,nd,sub,normal⟩
  obtain ⟨C,z,m⟩ := p W R t h child w hw v hv b hb small sz
  have e := close (v:=v) (R:=R) (w:=w) (b:=b) (C:=C) h hw hb hv sz z m
  exact e

theorem comparison (p : Target) : Twig.Comparison := Reduce.comparison (reduced p)
end
end DD.Weave
