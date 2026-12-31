import RP.SF167.RawBits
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
