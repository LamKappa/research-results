import DD.Time.Access
import DD.Sparse.Map
import DD.Sparse.Length
import Steiner.Transfer
/-! Sparse decoding and output. Adapted from the verified ST.SparseTime
convention, applied to exactly the fields of DD.Input. -/
namespace DD.Sparse
open KSum BT BT.One
variable (g : Input)

instance encodeSupport : Enc (Support g) :=
  ⟨fun i => put i.val,fun _ _ e => Subtype.ext (Enc.inj e)⟩

theorem promote_enc (l : List (Fin g.1)) (h : l ⊆ mentions g) :
    put l = put (promote g l h) :=
  (congrArg put (demote g l h)).symm.trans (put_map (l:=promote g l h) (f:=Subtype.val)
    (fun _ _ => rfl))

def readback (Y : Option (Finset (Edges g))) :=
  Words.framed Wire.natCodec.list (Y.map fun A => (canonical A).map Fin.val)

variable {Γ : Scope} {g : Γ.I → Input}

theorem dataTime (n : Γ.I → ℕ) :
    Words.Efficient Γ (fun i => DD.data (n i)) := by
  have id := Words.Efficient.fin (Γ:=Γ) n
  have q := Words.Efficient.nat Γ
  exact ((id.pair id).pair (q.pair q)).list.pair id.list

theorem decode_time (s : Fast Γ (fun i => encode (g i))) :
    Time.Access Γ (fun i => net (g i)) (fun i => price (g i))
      (fun i => vertices (g i)) (fun i => edges (g i)) ∧
    Fast Γ (fun i => terms (g i)) := by
  have raw := Words.read_nat (n:=fun i => (g i).1)
    (r:=fun i => (data (g i).1).put (g i).2) s
  have data := (dataTime (Γ:=Γ) (fun i => (g i).1)).readAlone (x:=fun i => (g i).2) raw.2
  have es : Fast Γ (fun i => edges (g i)) := data.fst.length.finRange data.fst.listLength
  have full : GraphData Γ (fun i => graph (g i)) (fun i => price (g i)) := by
    constructor
    · intro Δ u e he
      exact (Words.index (data.fst.via u) he).fst
    · intro Δ u e he
      have z := (Words.index (data.fst.via u) he).snd
      exact z.fst.cast.qdiv z.snd.cast
  have names : Fast Γ (fun i => mentions (g i)) := by
    have x := es.map (fun i j => ((graph (g i)).ends j).1)
      (fun u e he _ => (full.ends u e he).fst)
    have y := es.map (fun i j => ((graph (g i)).ends j).2)
      (fun u e he _ => (full.ends u e he).snd)
    exact (data.snd.append x).append y
  have dom : Fast Γ (fun i => vertices (g i)) := names.of_put (fun _ => promote_enc ..)
  have sub : GraphData Γ (fun i => net (g i)) (fun i => price (g i)) := by
    constructor
    · exact fun u e he => (full.ends u e he).of_put (fun _ => rfl)
    exact fun u e he => full.price u e he
  exact ⟨Time.Access.full sub dom es (fun i => vertex_full (g i)) (fun i => edge_full (g i)),
    data.snd.of_put fun i => promote_enc (g i) _ (included (g i))⟩

theorem write_time {Y : ∀ i, Option (Finset (Edges (g i)))} (h : Fast Γ Y) :
    Fast Γ (fun i => readback (g i) (Y i)) :=
  Words.write_option (Words.Efficient.nat Γ).list
    (h.optionMap (fun _ A => (canonical A).map Fin.val) (fun _ _ h _ => Words.vals h.setList))

def Realizable (U : ∀ g : Input, Option (Finset (Edges g))) :=
  ∀ {Γ : Scope} (g : Γ.I → Input), Fast Γ (fun i => encode (g i)) →
    Fast Γ (fun i => U (g i))

theorem machine {U : ∀ g : Input, Option (Finset (Edges g))} (h : Realizable U) :
    ∃ (p : Turing.Machine) (d : ℕ), ∀ g : Input,
      Turing.Runs p (encode g) (readback g (U g)) (((encode g).length + 2)^d) := by
  have p : Poly length (fun g => (encode g).length) := Poly.base
  have hw : Fast (Words.inputScope encode length p) (fun i => readback i (U i)) :=
    write_time (Γ:=Words.inputScope encode length p) (g:=fun i => i) (Y:=U)
      (h (Γ:=Words.inputScope encode length p) (fun i => i) (Words.input_fast encode length p))
  exact (Control.words operators (bits:=encode) (out:=fun i => readback i (U i)) p hw).turing
end DD.Sparse
