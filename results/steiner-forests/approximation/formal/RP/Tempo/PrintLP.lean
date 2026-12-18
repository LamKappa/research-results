import RP.Tempo.RawBits
namespace Tempo.Stack
open QCode Bin

theorem with_raw {I : Type} {w : I → Word} {l : I → Tape}
    (h : Easy (fun i => enc (w i)) l) :
    ∃ p : Cmd, ∃ e : ℕ, ∀ i,
      Complete p (encode (w i)) (l i) ((Scale.limbs.size (w i)+2)^e) := by
  obtain ⟨f,hf,ht⟩ := h.get
  let s := fun i => Scale.limbs.size (w i)
  have hs : Small s (scale (fun i => enc (w i))) :=
    ((Small.const _ 3).mul (Small.refl _)).mono (fun i => size_word _)
  have hp := (Small.const _ (factor f+2)).mul (hs.trans ht)
  obtain ⟨k,hk⟩ := ((Small.const _ 20).mul hp).add (Small.const _ 6)
  refine ⟨lower f ⨟ rawBits,k,fun i => ?_⟩
  have he := stack_transfer f (enc (w i))
  rw [hf i] at he
  exact more (raw_after he) (hk i)

theorem print_words {I : Type} {w : I → Word} {l : I → List Write.Token}
    (h : Ready .limbs w l) :
    ∃ p : Cmd, ∃ e : ℕ, ∀ i,
      Complete p (encode (w i)) (Write.send (l i)) ((Scale.limbs.size (w i)+2)^e) := by
  obtain ⟨p,hp,ht⟩ := h.use
  let x := fun i => enc (w i)
  have hw : Easy x w := Good.self _
  have hs : Small (scale x) (fun i => Bin.charge p (w i)) :=
    Small.trans (((Small.const _ 2).mul (Small.refl _)).mono (fun i => amount_word _)) ht
  exact with_raw ((simulation _ hw hs).post hp).outputs
end Tempo.Stack

namespace Tempo.Source.Sheet
open QCode R85 R85.Input Stack
noncomputable section

theorem wire : ∃ b : Cmd, ∃ k : ℕ, ∀ p : Sheet,
    Complete b (encode p.supply) (Sparse.encode p.a)
      (min ((p.bits+2)^k) (((encode p.supply).length+2)^k)) := by
  obtain ⟨c,e,he⟩ := print_words (fields .limbs)
  obtain ⟨k,hk⟩ := ((uniform .limbs).add (Small.const _ 2)).pow e
  refine ⟨c,max k e,fun p => ?_⟩
  have ht := he p
  rw [labels,Write.exact] at ht
  apply more ht
  apply le_min
  · exact (hk p).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  exact (Nat.pow_le_pow_left (Nat.add_le_add_right (measure (p.supply)).1 2) e).trans
    (Nat.pow_le_pow_right (by omega) (le_max_right ..))

theorem print :
    ∃ b : Cmd, ∃ k : ℕ, ∀ p : Sheet,
      Complete b (encode p.supply) (Sparse.encode p.a)
        (min ((p.bits+2)^k) (((encode p.supply).length+2)^k)) ∧
      (∀ Z : R85.Matrix.Problem p.a.ID p.a.Name, ∀ u,
        Complete b (encode p.supply) (Wire.table Z) u → Z=Sparse.program p.a) ∧
      ((R85.Matrix.realCosts p.matrix).Nonempty ↔ p.a.graph.possible) ∧
      (∀ F,p.a.graph.serves F →
        ∃ z,R85.Matrix.original z=Net.paidBits F ∧ R85.Matrix.holds p.matrix.rows z) := by
  obtain ⟨c,k,hc⟩ := wire
  exact ⟨c,k,fun p => ⟨hc p,
    fun Z _ e => (Sparse.distinct p.a Z).mp (single_output e (hc p)),
    Sparse.genuine _,fun F h => Sparse.valid_for_all _ h⟩⟩

end
end Tempo.Source.Sheet
