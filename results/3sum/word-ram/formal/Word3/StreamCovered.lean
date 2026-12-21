import Word3.StreamScatterSpec
import Word3.StreamLoad

/-! Reduction of flat label-address records to the compact row contracts. -/

set_option maxRecDepth 9000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000
set_option autoImplicit false
namespace Word3.Stream.Rates
open Word3.Ram Word3.Transform Word3.Wiring Word3.ReadTable

variable {p m k v i j a b c o e count : ℕ} [Fact p.Prime]
    {X : Type} [Fintype X] {mem : Store}
    {code : ℕ → ℕ} {val : ℕ → ℤ} {L : Coding p m k i j a b c o}
    {x : In1 p m k v (Tail p e)} {y : In2 p m k v X (Tail p e)}
    {F : X → flat k v → FKey p m}

theorem panel_supplied {A G : Type} {base depth tail n g : ℕ}
    (ea : A ≃ Fin n) (eg : G ≃ Fin g)
    (z : (Fin depth → A) → (Fin tail → G) → ℤ)
    (hin : ∀ h w, mem (base+(Numbering.vectors ea depth h).val*g^tail+
        (Numbering.vectors eg tail w).val) = z h w) :
    Slab mem base (numbered (panel ea eg z)) := by
  intro r l
  let h := (coordinates ea depth).symm (unrank r)
  let w := (coordinates eg tail).symm l
  have hh : (Numbering.vectors ea depth h).val = r.val := by
    rw [← number_eq]
    unfold h
    rw [Equiv.apply_symm_apply]
    exact congrArg Fin.val (number_unrank r)
  have hw : (Numbering.vectors eg tail w).val = Kron.offset l := by
    rw [← number_eq]
    unfold w
    rw [Equiv.apply_symm_apply]
  have hresult := hin h w
  rw [hh,hw] at hresult
  exact hresult

theorem Covers.supplied (h : Covers L x y F count code val)
    (hd : mem 0 = (v : ℤ)) (he : mem 1 = (e : ℤ))
    (hout : Scatter.Written (volume p m k v i j a b c o e) count code val 0 mem) :
    Supplied L x y F mem := by
  let E := permute v k
  refine ⟨hd,he,?_,?_⟩
  · apply panel_supplied L.srcA (alphabet p)
    intro z s
    let head := (Reorder.change E).symm (Blocks.perm z).1
    let leaf := (Reorder.change E).symm (Blocks.perm z).2.1
    let low := (Reorder.change E).symm (Blocks.perm z).2.2
    have haddr := leftAddr_bounds L head leaf low s
    have hm := (hout _ haddr.1 haddr.2).trans (h.left head leaf low s)
    have hk : leftAddr L head leaf low s = (slots p m k v i j a b c o e).left +
        (Numbering.vectors L.srcA v z).val * p^e + (Numbering.labels p e s).val := by
      unfold leftAddr head leaf low E
      simp only [Equiv.apply_symm_apply,Prod.eta,Equiv.symm_apply_apply]
    rw [hk] at hm
    exact hm
  · apply panel_supplied L.srcB (alphabet p)
    intro z s
    let right := (Reorder.change E).symm (Blocks.perm z).1
    let low := (Reorder.change E).symm (Blocks.perm z).2.1
    let label := (Reorder.change E).symm (Blocks.perm z).2.2
    have haddr := rightAddr_bounds L right low label s
    have hm := (hout _ haddr.1 haddr.2).trans (h.right right low label s)
    have hk : rightAddr L right low label s = (slots p m k v i j a b c o e).right +
        (Numbering.vectors L.srcB v z).val * p^e + (Numbering.labels p e s).val := by
      unfold rightAddr right low label E
      simp only [Equiv.apply_symm_apply,Prod.eta,Equiv.symm_apply_apply]
    rw [hk] at hm
    apply hm.trans
    unfold rawRight
    apply Finset.sum_congr rfl
    intro l _
    have hiff : Reorder.change E (F l) = (Blocks.perm z).2.2 ↔ F l = label :=
      (Reorder.change E).eq_symm_apply.symm
    change (if F l = label then y right l low s else 0) =
      (if Reorder.change E (F l) = (Blocks.perm z).2.2 then y right l low s else 0)
    simp only [hiff]

end Word3.Stream.Rates
