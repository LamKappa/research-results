import Word3.RankSideState

namespace Word3.Rank.Deploy.Job
open Word3.Ram Carry Collision Grouped Partition DotRam FieldRam
variable {p k a b c s w : ℕ} [Fact p.Prime] {J : Job p k} {m : Store}
variable {P : Plan p J.dim a (b+c)}

def left (J : Job p k) := keysSide J.x.A J.ids J.positions 0
def right (J : Job p k) := keysSide J.x.B (J.ids+J.n) (J.positions+J.n) J.x.a
def target (J : Job p k) :=
  keysSide J.x.C (J.ids+2*J.n) (J.positions+2*J.n) (J.x.a+J.x.b)

def row (J : Job p k) (j : ℕ) := menu p J.dim (2*k) (atRow p J.dim (2*k) j)

structure Available (J : Job p k) (P : Plan p J.dim a (b+c)) (s w : ℕ) (m : Store)
    (u v z : ℤ → ℕ) : Prop where
  checks : BinData.Prepared J.D P J.shared (J.left u) (J.right v) (J.target z)
    J.digits k (2*k) s w J.n
  read : ∀ j < J.H, BinData.Ready m J.D J.shared (J.left u) (J.right v) (J.target z)
    (J.row j) J.digits j

theorem State.available (h : J.State b c P m) (valid : J.Valid) (fit : J.Amount s w) :
    ∃ u v z, J.Available P s w m u v z := by
  have reg := fit.toFits.regions valid
  have order := reg.order
  have ha := valid.admissible.lengthA
  have hb := valid.admissible.lengthB
  have hc := valid.admissible.lengthC
  have hp := reg.idEnd
  have ht := reg.posEnd
  obtain ⟨u,cu,du⟩ := h.ids.left.encoded
  obtain ⟨v,cv,dv⟩ := h.ids.right.encoded
  obtain ⟨z,cz,dz⟩ := h.ids.target.encoded
  refine ⟨u,v,z,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_⟩
  · exact signed_sizes valid.admissible J.q
  · exact primaries_keys _
  · exact primaries_keys _
  · exact primaries_keys _
  · exact fit.for_side valid ha J.D.x cu (by decide) (by decide)
      (by unfold total Raw.total;omega) le_rfl (by omega) le_rfl (by omega)
  · exact fit.for_side valid hb J.D.y cv (by decide) (by decide)
      (by unfold total Raw.total;omega) (by omega) (by omega) (by omega) (by omega)
  · exact fit.for_side valid hc J.D.z cz (by decide) (by decide)
      (by unfold total Raw.total;omega) (by omega) (by omega) (by omega) (by omega)
  · exact reg.rowEnd.trans (by change J.ids ≤ J.tmp;omega)
  · exact fit.accum
  intro j hj
  have hd := h.fixed.directory
  have data := h.fixed.projections
  have raw := data.projections ⟨j,hj⟩
  refine ⟨⟨⟨⟨hd.rows,hd.stride,hd.scratch,hd.aID,hd.aPos,hd.aCount⟩,du,h.offsets.left⟩,
           hd.dimension,hd.digits,?_,?_⟩,
         ⟨⟨⟨hd.rows,hd.stride,hd.scratch,hd.bID,hd.bPos,hd.bCount⟩,dv,h.offsets.right⟩,
           hd.dimension,hd.digits,?_,?_⟩,
         ⟨⟨⟨hd.rows,hd.stride,hd.scratch,hd.cID,hd.cPos,hd.cCount⟩,dz,h.offsets.target⟩,
           hd.dimension,hd.digits,?_,?_⟩⟩
  · intro x hx i
    obtain ⟨r,rfl,he⟩ := index_exists (v := J.x.A) hx
    change m (J.digits+(0+primaryIndex J.x.A (J.x.A r))*J.dim+i.val) = _
    rw [he,Nat.zero_add]
    simpa only [all,Raw.allVectors,Fin.append_left,Fin.val_castAdd,Function.comp_apply] using
      data.values (Fin.castAdd J.x.c (Fin.castAdd J.x.b r)) i
  · intro x hx
    obtain ⟨r,rfl,he⟩ := index_exists (v := J.x.A) hx
    change m (J.rows+j*J.total+(0+primaryIndex J.x.A (J.x.A r))) = _
    rw [he,Nat.zero_add]
    simpa only [row,all,Raw.allVectors,Fin.append_left,Fin.val_castAdd,Function.comp_apply] using
      raw (Fin.castAdd J.x.c (Fin.castAdd J.x.b r))
  · intro x hx i
    obtain ⟨r,rfl,he⟩ := index_exists (v := J.x.B) hx
    change m (J.digits+(J.x.a+primaryIndex J.x.B (J.x.B r))*J.dim+i.val) = _
    rw [he]
    simpa only [all,Raw.allVectors,Fin.append_left,Fin.append_right,Fin.val_natAdd,
      Fin.val_castAdd,Function.comp_apply] using data.values (Fin.castAdd J.x.c (Fin.natAdd J.x.a r)) i
  · intro x hx
    obtain ⟨r,rfl,he⟩ := index_exists (v := J.x.B) hx
    change m (J.rows+j*J.total+(J.x.a+primaryIndex J.x.B (J.x.B r))) = _
    rw [he]
    simpa only [row,all,Raw.allVectors,Fin.append_left,Fin.append_right,Fin.val_natAdd,
      Fin.val_castAdd,Function.comp_apply] using raw (Fin.castAdd J.x.c (Fin.natAdd J.x.a r))
  · intro x hx i
    obtain ⟨r,rfl,he⟩ := index_exists (v := J.x.C) hx
    change m (J.digits+(J.x.a+J.x.b+primaryIndex J.x.C (J.x.C r))*J.dim+i.val) = _
    rw [he]
    simpa only [all,Raw.allVectors,Fin.append_right,Fin.val_natAdd,Function.comp_apply] using
      data.values (Fin.natAdd (J.x.a+J.x.b) r) i
  · intro x hx
    obtain ⟨r,rfl,he⟩ := index_exists (v := J.x.C) hx
    change m (J.rows+j*J.total+(J.x.a+J.x.b+primaryIndex J.x.C (J.x.C r))) = _
    rw [he]
    simpa only [row,all,Raw.allVectors,Fin.append_right,Fin.val_natAdd,Function.comp_apply] using
      raw (Fin.natAdd (J.x.a+J.x.b) r)

end Word3.Rank.Deploy.Job
