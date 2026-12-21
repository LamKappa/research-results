import Word3.LengthMachine

set_option autoImplicit false
namespace Word3.Ram
open Length
variable {D : Device} {m : Store} {b i a w n : ℕ}

theorem Length.run (hs : a+3 < D.words) (hb : 2 ≤ b) (hw : b ≤ D.limit) (hn : n ≤ D.limit)
    (h1 : m (a+1) = n) :
    ∃ u, Run D.input D.length D.words D.limit (measure a b) m u
      (54+37*size b n) ∧ Keep m u a (a+4) ∧ u a = (size b n:ℤ) := by
  let x := set m a 0
  let y := set x (a+2) b
  let z := set y (a+3) 1
  have r₁ : Run D.input D.length D.words D.limit (.atom (.const a 0)) m x 16 :=
    .atom (show a < D.words by omega) (Nat.zero_le _)
  have r₂ : Run D.input D.length D.words D.limit (.atom (.const (a+2) b)) x y 16 :=
    .atom (show a+2 < D.words by omega) (show (b:ℤ).natAbs ≤ D.limit by simpa)
  have r₃ : Run D.input D.length D.words D.limit (.atom (.const (a+3) 1)) y z 16 :=
    .atom hs (show (1:ℤ).natAbs ≤ D.limit by omega)
  have hi : 0+size b n ≤ D.limit := by rw [zero_add];exact (below _ _).trans hn
  obtain ⟨u,hr,hk,he⟩ := loop (m:=z) hs hb hn hi (by simp [z,y,x,set])
    (by simp [z,y,x,set,h1]) (by simp [z,y,set]) (set_same ..)
  have k : Keep m z a (a+4) :=
    ((Keep.store m 0 le_rfl (by omega)).trans
      (Keep.store x b (by omega) (by omega))).trans (Keep.store y 1 (by omega) (by omega))
  rw [show 54+37*size b n=16+(16+(16+(3+37*size b n)+1)+1)+1 by omega]
  exact ⟨u,.seq r₁ (.seq r₂ (.seq r₃ hr)),k.trans hk,by simpa using he⟩

variable {X : Type} {C : Context X} {N : X → ℕ}

theorem NatFast.length (h : NatFast C N) (hb : 2 ≤ b) :
    NatFast C (fun x => size b (N x)) := by
  have t : Tiny C.n (fun x => size b (N x)) := h.word.bit_size.of_le fun x => width hb _
  obtain ⟨k,hk⟩ := t
  refine ⟨by simpa using (h.word.of_le fun x => below b (N x)),?_⟩
  intro a ha
  obtain ⟨p⟩ := Fast.program h (a+1) (by omega)
  let top := Max.max p.finish (a+4)
  have lu : p.finish ≤ top := le_max_left _ _
  have lv : a+4 ≤ top := le_max_right _ _
  refine ⟨.seq p.code (measure a b),top,by omega,
    p.clock+(37+k)+1+55+1,p.word+b,?_⟩
  intro x D m init
  obtain ⟨z,t,hr,ht,hk',hv⟩ := p.run (init.weaken lu (Nat.le_add_right ..))
  have hi := hr.safe init.valid (a+1)
  rw [hv,Int.natAbs_natCast] at hi
  have hw := (fixed (size_two (C.n x)) b).trans (init.width (by omega))
  obtain ⟨u,hu,ku,eu⟩ := Length.run (init.addr (by omega)) hb hw hi hv
  refine ⟨_,_,.seq hr hu,?_,(hk'.expand (by omega) lu).trans (ku.expand le_rfl lv),eu⟩
  have pos := bits_two (C.n x)
  have t₀ := plus_bound pos (plus_bound pos ht (times_bound (fixed pos 37) (hk x))) (fixed pos 55)
  rwa [show t+(54+37*size b (N x))+1=t+37*size b (N x)+55 by omega]

theorem NatFast.log (h : NatFast C N) (hb : 2 ≤ b) :
    NatFast C (fun x => Nat.log b (N x)) :=
  ((h.length hb).sub (NatFast.const C 1)).change fun x => by
    by_cases he : N x=0 <;> simp [size,he]

theorem NatFast.clog (h : NatFast C N) (hb : 2 ≤ b) :
    NatFast C (fun x => Nat.clog b (N x)) :=
  ((h.sub (NatFast.const C 1)).length hb).change fun x => (upper hb (N x)).symm

theorem NatFast.bits (h : NatFast C N) :
    NatFast C (fun x => Ram.bits (N x)) :=
  (((h.add (NatFast.const C 2)).log (by decide : 2 ≤ 2)).add
    (NatFast.const C 2)).change (fun _ => by simp [Ram.bits,Nat.log2_eq_log_two])

end Word3.Ram
