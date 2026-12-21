import Word3.Tour
set_option autoImplicit false
namespace Word3.Ram
variable {X : Type} {C E H : Context X} {x : X} {D : Device} {m u v : Store}
    {a b k w n : ℕ} {L N F : X → ℕ}
namespace Tour
open Finset
variable {T : Tour C N} {i h : ℕ} {q : Code} {cost : X → ℕ → ℕ}

def volume (L : ℕ → ℕ) (i : ℕ) := ∑ j ∈ range i, (L j+1)
def clock (n k : ℕ) (L : ℕ → ℕ) (i : ℕ) := 3 + volume L i * bits n^(k+21+1)

theorem advance (n k : ℕ) (L : ℕ → ℕ) (i : ℕ) :
    (16+charge n (L i) k+1) + clock n k L i + 4 ≤ clock n k L (i+1) := by
  have h := charge.extra (le_refl (charge n (L i) k)) 21
  unfold clock volume
  unfold charge at h
  rw [sum_range_succ,Nat.add_mul];unfold charge;omega

theorem clock_bound (n k : ℕ) (L : ℕ → ℕ) (i : ℕ) :
    clock n k L i ≤ charge n (volume L i) (k+21+1+3+1) := by
  have h := charge.repeat (n:=n) (l:=volume L i) (le_refl (bits n^(k+21+1)))
  rw [Nat.mul_comm] at h
  rw [clock,Nat.add_comm]
  exact charge.extra h 3

def paid (N : X → ℕ) (cost : X → ℕ → ℕ) (j : Index N) :=
  cost j.1.1 j.1.2.val

theorem loop (r : Init C x D m a w) (big : C.first+2 ≤ a)
    (hs : b ≤ a) (hw : h ≤ w)
    (run : ∀ {j D y}, Init T.stage j D y b h →
      Achieves D q y (charge (T.stage.n j) (paid N cost j) k) (T.next j D y))
    (start : T.Live x D m i u) :
    Achieves D (.loop C.first (.seq (reduce C.first) q)) u
      (clock (C.n x) k (cost x) i) (T.state x D m 0) := by
  apply Achieves.loop (Inv:=T.Live x D m) (T:=clock (C.n x) k (cost x))
    (r.addr (by omega)) (Nat.le_add_right ..) (fun _ a => ⟨a.index,a.state⟩) _ start
  intro j y h₀
  have hn := h₀.index
  obtain ⟨hdec,hy⟩ := T.tick r big h₀
  let s : Index N := (⟨x,⟨j,h₀.left⟩⟩,m)
  have ready : Init T.stage s D (set y C.first j) b h :=
    ⟨hy,hs.trans r.room,r.cells,r.short,r.width hw,hdec.safe h₀.fits⟩
  obtain ⟨z,t,hcode,ht,hz,hz₀,hz₁⟩ := run ready
  change t ≤ charge (C.n x) (cost x j) k at ht
  exact ⟨by omega,_,advance _ _ _ j,z,_,.seq hdec hcode,by omega,
    hz,Nat.le_of_lt h₀.left,hz₀,hz₁,hcode.safe ready.valid⟩

end Tour
end Word3.Ram
