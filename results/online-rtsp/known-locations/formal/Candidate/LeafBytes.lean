import Candidate.SelectedPrice
namespace OnlineRTSP.Enclose
open Listing

/-- Signed chart entries are biased by 40,000,000, then use 27 bits each. -/
def residual (n k : Nat) : Int :=
  (((n >>> (27*k)) % 134217728 : Nat) : Int) - 40000000

def chartWord (n : Nat) : Chart :=
  ⟨residual n 0,residual n 1,residual n 2,residual n 3,residual n 4,residual n 5⟩

/-- The list is in manuscript order, low word first. A code uses 43 bits. -/
def decodeCode (n : Nat) : Code :=
  ⟨n%8,(n >>> 3)%32768,(n >>> 18)%8,(n >>> 21)%16384,
    (n >>> 35)%128,decide ((n >>> 42)%2=1)⟩

def menuWord (n : Nat) : List Code :=
  (List.range (n%64)).map (fun j => decodeCode (n >>> (6+43*j)))

def stamp (z n : Nat) := Schedule.leaf (chartWord z) (menuWord n)

def px := Schedule.node false
def xx := Schedule.node true

theorem joinCheck {i : Nat} {t t₁ t₂ : Tile} {b : Bool} {l r : Schedule}
    (u : l.accept i t₁=true) (v : r.accept i t₂=true)
    (ok : ((t.field b).balanced && decide (t.down b=t₁ ∧ t.up b=t₂))=true) :
    (Schedule.node b l r).accept i t=true := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [Schedule.accept,ok.1,ok.2.1,ok.2.2,u,v];rfl

end OnlineRTSP.Enclose
