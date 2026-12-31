import BOne.BucketsPhysical

/-! The actual one-write-per-primary table construction. Signed sums
are used before colours start, fixed-length mixed radix thereafter.
Each call includes a zero pass over the whole active site domain. -/
set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 7900
set_option synthInstance.maxSize 8192
noncomputable section
namespace BOne.Window.Side
open Word3 Word3.Ram
variable {κ p m k w U cut : ℕ} [hp : Fact p.Prime] {T : Setup.Rig κ p m k}
variable {X : Type} {E : Context X} {π : X → Board T w U cut}
  (s : Side) (e : Embeds E (Board.ctx T w U cut) π) {B : X → ℕ}

include e
theorem fill (hb : NatFast E B) (f : Fill.Free E B (fun x => (π x).r.bins)) :
    Does E (fun x => (π x).r.bins + s.count (π x).r)
      (Fill.Done E B (fun x => s.buffer (π x).r)) := by
  let S := s.column π
  let r := S.inside f
  let lift := e.chain r
  have hn := e.nat s.length_fast
  have idx := S.index f hn
  have slot := s.code_fast lift (i:=fun j => j.1.2) idx
  have prev : Ram.Fast (S.stage f) S.old :=
    S.load f hb slot (s.previous lift (fun j => j.1.2.val+1) (fun j => (S.place j).val))
  have body : Ram.Fast (S.stage f) S.value := by
    have a := s.payload_fast lift (i:=fun j => j.1.2) idx
    have b := s.factor_fast lift
    exact (a.add (b.mul prev)).change (fun j => (s.push _ j.1.2).symm)
  have zero : Fill.Local E (fun x => (π x).r.bins) S.empty := by
    intro Y C τ _ j _
    exact (Ram.Fast.const C 0).change (fun _ => (s.empty _ _).symm)
  exact S.fast f hb (e.nat Board.bins_fast) hn zero slot body

theorem stored {i : (x : X) → Fin (π x).r.bins}
    (hb : NatFast E B) (hi : NatFast E (fun x => (i x).val))
    (h : ∀ {x D m}, E.ready x D m →
       B x+(π x).r.bins ≤ D.words ∧ Fill.Installed m (B x) (s.buffer (π x).r)) :
    Ram.Fast E (fun x => s.buffer (π x).r (i x)) := by
  apply Ram.Fast.load (hb.add hi) _ (s.previous e (fun _ => 0) (fun x => (i x).val))
  intro x D m r
  exact ⟨(Nat.add_lt_add_left (i x).isLt _).trans_le (h r).1,(h r).2 _⟩

def layer (s : Side) (r : Page T w U) (j : ℕ) (u : Fin r.bins) :=
  Pockets.read (p^r.c) ((r.n+2)^U) (s.buffer r u) j

theorem inspect {i : (x : X) → Fin (π x).r.bins}
    (hb : NatFast E B) (hi : NatFast E (fun x => (i x).val))
    (h : ∀ {x D m}, E.ready x D m →
       B x+(π x).r.bins ≤ D.words ∧ Fill.Installed m (B x) (s.buffer (π x).r)) (j : ℕ) :
    NatFast E (fun x => (s.layer (π x).r j (i x)).1) ∧
    Ram.Fast E (fun x => (s.layer (π x).r j (i x)).2) := by
  obtain ⟨a,b⟩ := resources e
  exact Pockets.get_code a b (s.stored e hb hi h) (fun _ => Nat.pow_pos hp.out.pos) j

end BOne.Window.Side
