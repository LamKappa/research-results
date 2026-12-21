import Word3.SeriesBlock
import Word3.PanelCost

/-! Every boundary of the compact input, output and workspace is
computed by fixed-base powers, additions and comparisons. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
namespace Word3.Panel
open Ram Word3.Stream Word3.Stream.Rates ReadTable Transform Wiring
variable {X : Type} {C : Context X} {κ p m k i j a b c o : ℕ}
  {v e : X → ℕ}

theorem left_port (hv : Width C v) (he : Width C e) :
    NatFast C (fun x => (slots p m k (v x) i j a b c o (e x)).left) :=
  (NatFast.const C 97).add ((NatFast.const C 3).mul
    ((hv.capacity (Rad p (25*m) k)).max (he.capacity (width p))))

theorem right_port (hv : Width C v) (he : Width C e) :
    NatFast C (fun x => (slots p m k (v x) i j a b c o (e x)).right) :=
  (left_port (p:=p) (m:=m) (k:=k) (i:=i) (j:=j) (a:=a) (b:=b) (c:=c) (o:=o) hv he).add
    ((hv.capacity i).mul (he.capacity p))

theorem capacity (hv : Width C v) (he : Width C e) :
    NatFast C (fun x => volume p m k (v x) i j a b c o (e x)) := by
  have l := left_port (p:=p) (m:=m) (k:=k) (i:=i) (j:=j) (a:=a) (b:=b) (c:=c) (o:=o) hv he
  have two := NatFast.const C 2
  have y := (he.capacity p).mul (((hv.capacity i).add (hv.capacity j)).add (hv.capacity o))
  have u := (two.mul (hv.capacity i)).add (two.mul (hv.capacity j))
  have t := (((u.add (hv.capacity a)).add (hv.capacity b)).add (hv.capacity c)).add
    (two.mul (hv.capacity o))
  exact (l.add y).add ((he.capacity (width p)).mul t)

theorem last_eq (p m k v i j a b c o e : ℕ) :
    (slots p m k v i j a b c o e).result + o^v*p^e = volume p m k v i j a b c o e := by
  simp only [slots,packedPorts,volume,pipelineSpace,workEnd]; ring

theorem last_port (hv : Width C v) (he : Width C e) :
    NatFast C (fun x => (slots p m k (v x) i j a b c o (e x)).result) := by
  have h := capacity (p:=p) (m:=m) (k:=k) (i:=i) (j:=j) (a:=a) (b:=b) (c:=c) (o:=o) hv he
  apply (h.sub ((hv.capacity o).mul (he.capacity p))).change
  intro x
  rw [←last_eq,Nat.add_sub_cancel]

variable [Fact p.Prime]

theorem address_bounds {u t : ℕ} (L : Coding p m k i j a b c o)
    (h : flat k u → Dims.Head p (25*m)) (z : flat k u → Dims.Rest p (25*m))
    (q : flat k u → FKey p m) (s : Tail p t) :
    97 ≤ address L h z q s ∧ address L h z q s < volume p m k u i j a b c o t := by
  let P := slots p m k u i j a b c o t
  have h₀ : 97 ≤ P.left := Nat.le_add_right _ _
  have room : Room (volume p m k u i j a b c o t) i j a b c o (Rad p (25*m) k) u p
      (width p) t P := packedPorts_ok _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨_,_,ha,hb,hc,hd,he,hf,hg,hh,hi,hj,hk,hl⟩ := room
  let z' := Numbering.vectors L.dst u (Blocks.perm.symm
      (Reorder.change (permute u k) h, Reorder.change (permute u k) z,
       Reorder.change (permute u k) q))
  have := Kron.block_lt z'.isLt (Numbering.labels p t s).isLt
  change 97 ≤ P.result+z'.val*p^t+(Numbering.labels p t s).val ∧
    P.result+z'.val*p^t+(Numbering.labels p t s).val < _
  omega

end Word3.Panel
