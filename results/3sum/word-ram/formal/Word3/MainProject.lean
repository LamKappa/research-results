import Word3.MainCore
import Word3.MainSelected

/-! Install the eight header values, select the rows, compute the
labels and deletion flags, then return to the caller's coordinates. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1800
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 280000
namespace Word3.Main
open Ram Carry Probe.Axes Rank.Deploy
variable {κ p m k w : ℕ} [Fact p.Prime] {T : Routes.Kit κ p m k}
  {D : Device} {s y z : Store}
variable {N K : ℕ}
open Probe.Link.Launch
variable {j : Turn T w N K}

variable (P : Picker T w)

def ranks (j : Turn T w N K) := Setup.ranks j.x
def localSize (j : Turn T w N K) := unit j.x
def price (j : Turn T w N K) := cost j.x

def result (j : Turn T w N K) (_ : Store) (y : Store) := Product j.x j.q y

theorem call_selector (hn : P.N ≤ N) (K : ℕ) :
    Does (sent T w N K) price (Stays (sent T w N K) ranks localSize result) := by
  have hb := (sentBack T w N K).nat (Setup.ranks_read T w)
  apply framed_call (c:=P.code) (word:=P.d) (clock:=P.e) hb
  · intro j D s r
    exact ⟨front j.x,(pos j.x).le.trans ((before_end j.x 1 (by decide)).trans r.enter.room)⟩
  · intro j D s r hw _ hv
    have ports : Setup.Ports j.x D s := r.enter.live.1
    obtain ⟨y,t,h,c,d⟩ := P.run j.x j.q D.limit (view j s) (hn.trans j.1.big) hw
      r.input r.coeff (fun i => hv (Setup.ranks j.x+i))
    rw [ports.tape,ports.length]
    refine ⟨y,t,?_,?_,produced d r.coeff⟩
    · unfold localSize unit arena
      exact h
    · unfold price cost tick
      exact c

theorem select (hn : P.N ≤ N) (K : ℕ) :
    Does (start T w N K) price Picked := by
  have f := (phase T w N K).write
  have g := call_selector P hn K
  have h : Does (start T w N K) (fun j => 0+price j) Picked := by
    refine f.seq g (fun _ => rfl) (fun _ => rfl)
      (fun _ r => ⟨r.1,r.2.2.1,r.2.2.2.1⟩) ?_
    intro j D s u y _ a b
    have r : Product j.x j.q (view j y) := b.1
    have hi : Setup.ranks j.x + unit j.x ≤ ptr j.x 8 :=
      (pos j.x).le.trans (monotone j.x (by decide : 1 ≤ 8))
    have pref : before j u y := fun i h lt => b.2 i h (.inl lt)
    refine ⟨restore a.1 r pref,?_⟩
    intro i li
    have ei := hi.trans li
    have fi := (front j.x).trans ((Nat.le_add_right ..).trans ei)
    apply (b.2 i (.inr fi) (.inr ei)).trans
    apply a.2.2.2.2 _ (.inr fi)
    have below := (Setup.seq_at j.x (by decide : 0 ≤ 3)).trans
      ((Setup.limit_place j.x).trans ((Setup.coeff_le j.x).trans j.1.core))
    exact fun bad => Nat.not_lt_of_le
      (below.trans ((Nat.le_add_left ..).trans ei)) bad.2
  exact h.widen fun _ => (Nat.zero_add _).le

end Word3.Main
