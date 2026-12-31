import BOne.Service

/-! The scratch length is chosen after compiling the body. It is
installed by a literal instruction chosen before n. Thus the body
proof cannot use a preinitialised size register for free. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 490000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192
namespace BOne.Window
open Word3 Word3.Ram
variable {κ p m k w U cut : ℕ} [Fact p.Prime] {T : Setup.Rig κ p m k}

structure Board (T : Setup.Rig κ p m k) (w U cut : ℕ) where
  r : Page T w U
  K : ℕ
  lo : 1 ≤ K
  hi : K ≤ r.n
  large : cut ≤ r.n

namespace Board
variable (b : Board T w U cut)

structure Ready (b : Board T w U cut) (D : Device) (y : Store) : Prop where
  source : b.r.Input D.input
  len : D.length = b.r.start-9
  space : b.K+b.r.area ≤ D.words
  sizeWord : y 0 = (b.K:ℤ)

def ctx (T : Setup.Rig κ p m k) (w U cut : ℕ) : Context (Board T w U cut) where
  n b := b.r.n
  first := 1
  fence := Board.K
  ready := Ready
  stable := fun h e => ⟨h.source,h.len,h.space,(e _ (.inl (by decide))).trans h.sizeWord⟩

def Done (b : Board T w U cut) (_ : Device) (_ y : Store) : Prop := b.r.Result b.K y
def bill (b : Board T w U cut) := b.r.time

theorem build (h : Does (ctx T w U cut) bill Done) : Nonempty (Body T w U) := by
  obtain ⟨c,s,d,e,q⟩ := h
  let K := max cut (s+1)
  refine ⟨⟨K,.seq (.atom (.const 0 K)) c,e+17+1,d,?_⟩⟩
  intro r v src y hn hw room ready _ safe
  have h₁ : 1 ≤ K := (Nat.le_add_left ..).trans (le_max_right ..)
  have h₂ : s ≤ K := (Nat.le_add_right ..).trans (le_max_right ..)
  let b : Board T w U cut := ⟨r,K,h₁,hn,(le_max_left ..).trans hn⟩
  let D : Device := ⟨src,r.start-9,K+r.area,v⟩
  have first : Run src D.length D.words v (.atom (.const 0 K)) y (Ram.set y 0 K) 16 :=
    .atom (show 0 < K+r.area by omega)
      (show (K:ℤ).natAbs ≤ v by omega)
  have a : Init (ctx T w U cut) b D (Ram.set y 0 K) s d :=
    ⟨⟨ready,rfl,le_rfl,set_same ..⟩,h₂,Nat.le_add_right ..,room,hw,first.safe safe⟩
  obtain ⟨out,t,run,fee,ans⟩ := q a
  have cost : t ≤ charge r.n r.time e := fee
  refine ⟨out,_,first.seq run,?_,ans⟩
  rw [show 16+t+1 = t+17 by omega]
  exact charge.extra cost 17

def Compiled (T : Setup.Rig κ p m k) (w U : ℕ) :=
  ∃ cut, Does (ctx T w U cut) bill Done

theorem users (h : Compiled T w (Main.U κ p w)) : Nonempty (Caller.Devices T w) := by
  obtain ⟨_,q⟩ := h
  obtain ⟨a⟩ := build q
  exact a.devices

end Board
end BOne.Window
