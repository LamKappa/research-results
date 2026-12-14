import ST.SearchTime
import Steiner.Transfer
/-! The external algorithm: on input bits alone, execute the search on
the decoded graph, then emit the status bit and original record indices. -/
namespace ST
open KSum BT BT.One

def model (g : Wire.Instance) : Problem (Fin g.1) (Fin g.2.1.length) :=
  ⟨Wire.graph g,Wire.edges g,Wire.price g,Wire.terminals g⟩

theorem model_good (g : Wire.Instance) : (model g).Good := by
  constructor
  · intro i; change 0 ≤ Wire.price g i;unfold Wire.price;positivity
  exact fun i => List.mem_finRange i

noncomputable def word (g : Wire.Instance) : List Bool :=
  Words.framed Wire.natCodec.list (((model g).solve Alphabet).map (List.map Fin.val))

def first : Alphabet := ⟨0,Nat.pow_pos (by decide : 0<2)⟩

theorem fast_word {Γ : Scope} {g : Γ.I → Wire.Instance}
    (s : Fast Γ (fun i => Wire.input.put (g i))) :
    Fast Γ (fun i => word (g i)) := by
  have d := Words.kFields s
  have k : Time.Known Γ (fun i => model (g i)) :=
    ⟨d.graph,d.edges,d.terminals,d.vertices.domain (fun _ i => List.mem_finRange i)⟩
  have v := k.solve first
  exact Words.write_option (Words.Efficient.nat Γ).list
    (v.optionMap (fun _ => List.map Fin.val) (fun _ _ hv _ => Words.vals hv))

theorem computed :
    ∃ (p : Turing.Machine) (d : ℕ), ∀ g : Wire.Instance,
      Turing.Runs p (Wire.input.put g) (word g) (((Wire.input.put g).length+2)^d) := by
  let bits := Wire.input.put
  let base := fun i => (bits i).length
  have s : Poly base (fun i => (bits i).length) := Poly.base
  have h : Fast (Words.inputScope bits base s) word :=
    fast_word (Γ:=Words.inputScope bits base s) (g:=fun i => i) (Words.input_fast bits base s)
  exact (Control.words operators (bits:=bits) (out:=word) s h).turing
end ST
