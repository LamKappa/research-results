import RP.SF167.TimeSearch
import RP.SF167.Ratio
namespace Tempo.Source
open QCode Finset R67 R67.Input

/-- No arrays are indexed by the ambient universe of isolated vertices. -/
structure Sheet where
  n : ℕ
  a : Instance n

namespace Sheet
def count (p : Sheet) := p.a.edges.length+p.a.needs.length
def bits (p : Sheet) := p.count+widthOf p.n+p.a.numBits+p.a.denBits
def supply (p : Sheet) := graphWord p.a
def charge (p : Sheet) : Scale → ℕ
  | .cells => p.count
  | .limbs => p.bits
def maximum (p : Sheet) : Scale → ℕ
  | .cells => 0
  | .limbs => p.bits

theorem cell (p : Sheet) (m : Scale) {k : ℕ} (hk : widthOf k ≤ p.bits) :
    room m k ≤ p.maximum m+4 := by
  change m.size [(k:ℚ)] ≤ _
  rw [Scale.more,Scale.empty]
  cases m with
  | cells => simp [Scale.volume,maximum]
  | limbs =>
    have ht := log_le ((width_iff _ _).mp hk)
    simp [Scale.volume,maximum]
    omega

theorem index (p : Sheet) (m : Scale) (i : Fin p.n) :
    room m i ≤ p.maximum m+4 :=
  p.cell m (k:=i.val) (le_trans ((width_iff _ _).mpr
    (i.isLt.le.trans ((width_iff _ _).mp (le_refl (widthOf p.n))))) (by unfold bits;omega))

theorem need (p : Sheet) (m : Scale) (d : Fin p.n × Fin p.n) :
    room m d ≤ 16+3*p.maximum m :=
  (room.pair_le m d.1 d.2).trans (by have := p.index m d.1;have := p.index m d.2;omega)

theorem edge (p : Sheet) (m : Scale) (e : Edge p.n) (he : e ∈ p.a.edges) :
    room m e ≤ 52+9*p.maximum m := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp he
  have hn : widthOf (p.a.edges.get i).num ≤ p.a.numBits :=
    single_le_sum (f:=fun j : p.a.ID => widthOf (p.a.edges.get j).num)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hd : widthOf ((p.a.edges.get i).pred+1) ≤ p.a.denBits :=
    single_le_sum (f:=fun j : p.a.ID => widthOf ((p.a.edges.get j).pred+1))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  have hc := p.cell m (k:=(p.a.edges.get i).num) (by unfold bits;omega)
  have hp := p.cell m (k:=(p.a.edges.get i).pred+1) (by unfold bits;omega)
  let e := p.a.edges.get i
  have hm := room.pair_le m e.num (e.pred+1)
  have ht := p.need m (e.left,e.right)
  exact (room.pair_le m (e.left,e.right) (e.num,e.pred+1)).trans (by unfold e at *;omega)

theorem input (p : Sheet) (m : Scale) :
    m.size p.supply ≤ 16+2*p.maximum m + p.count*(216+36*p.maximum m) := by
  have hs := room.total m (l:=p.a.edges) (x:=52+9*p.maximum m) (p.edge m)
  have hd := room.total m (l:=p.a.needs) (x:=16+3*p.maximum m) (fun d _ => p.need m d)
  have hn := p.cell m (k:=p.n) (by unfold bits;omega)
  refine (room.pair_le m p.n (p.a.edges,p.a.needs)).trans ?_
  have ht := room.pair_le m p.a.edges p.a.needs
  unfold count
  simp only [Nat.add_mul,Nat.mul_add] at *
  nlinarith

theorem uniform (m : Scale) :
    Small (fun p : Sheet => p.charge m) (fun p => m.size p.supply) := by
  let s := fun p : Sheet => p.charge m
  have hc : Small s count := (Small.refl _).mono fun p => by
    cases m <;> simp only [s,charge,bits] <;> omega
  have ht : Small s (fun p => p.maximum m) := (Small.refl _).mono fun p => by
    cases m <;> simp [s,charge,maximum]
  exact (((Small.const _ 16).add ((Small.const _ 2).mul ht)).add (hc.mul
    ((Small.const _ 216).add ((Small.const _ 36).mul ht)))).mono fun p => p.input m

theorem same : Function.Injective supply := by
  rintro ⟨n,⟨l,d⟩⟩ ⟨n',⟨l',d'⟩⟩ e
  have ht : word (n,(l,d))=word (n',(l',d')) := e
  change pair (word n) (word (l,d))=pair (word n') (word (l',d')) at ht
  have he := congrArg Tempo.first ht
  rw [first_pair,first_pair] at he
  have h := QCode.sep he
  subst n'
  have hd := congrArg rest ht
  rw [rest_pair,rest_pair] at hd
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (QCode.sep hd)
  rfl

theorem given (m : Scale) :
    Given m supply (fun p => p.a.core) := from_word m (fun p : Sheet => p.a)
end Sheet
end Tempo.Source
