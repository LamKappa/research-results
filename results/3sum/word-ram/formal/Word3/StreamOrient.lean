import Word3.StreamTranspose

/-! All entries stay compact during the exchange of the tail and key axes. -/

namespace Word3.Stream
open Word3.Ram Word3.Kron

variable {I m n : Store} {s w l p q slot i j d e X F : ℕ}

def number (x : Index i d) : Fin (i^d) := ⟨offset x, offset_lt x⟩

def unrank {i d : ℕ} (v : Fin (i^d)) : Index i d :=
  if hi : 0 < i then digits hi d v.val
  else fun k =>
    have hpos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
    have hz : i = 0 := Nat.eq_zero_of_not_pos hi
    have hv := v.isLt
    have h : i^d = 0 := by rw [hz, Nat.zero_pow hpos]
    False.elim (by omega)

theorem unrank_number (x : Index i d) : unrank (number x) = x := by
  unfold unrank
  split
  · exact digits_offset _ x
  · rename_i h
    funext k
    have ht : 0 < i := Nat.lt_of_le_of_lt (Nat.zero_le _) (x k).isLt
    exact False.elim (h ht)

theorem number_unrank (v : Fin (i^d)) : number (unrank v) = v := by
  obtain ⟨x,hx⟩ := reach v.isLt
  have he : v = number x := Fin.ext hx.symm
  rw [he,unrank_number]

def numbered (x : Index i d → Vec j e) : Fin (i^d) → Vec j e := fun k => x (unrank k)
def exchange (x : Index i d → Vec j e) : Index j e → Vec i d := fun q p => x p q

theorem slab_capped {x : Fin F → Vec i d}
    (hx : Slab m p x) (hX : SlabCap x X) (hw : X ≤ w) : Capped m p (F*i^d) w := by
  intro r hr
  have hi : 0 < i^d := by by_contra h; simp [Nat.eq_zero_of_not_pos h] at hr
  obtain ⟨u,v,hv,rfl⟩ := split_index hi hr
  obtain ⟨k,rfl⟩ := reach hv
  rw [← Nat.add_assoc, hx u k]
  exact (hX _ _).trans hw

theorem transpose_slab {x : Index i d → Vec j e}
    (hl : TxSpace slot p q (i^d) (j^e) s w) (hd : TxInput slot p q (i^d) (j^e) m)
    (hx : Slab m p (numbered x)) (hX : ∀ k, Bounded (x k) X) (hw : X ≤ w) :
    ∃ n, Run I l s w (transpose slot) m n (39+158*(i^d*j^e)) ∧
      Slab n q (numbered (exchange x)) ∧ Frame 4 q (j^e*i^d) m n := by
  obtain ⟨n,hr,ht,hf⟩ := transpose_run (I := I) (l := l)
    hl hd (slab_capped hx (fun u => hX (unrank u)) hw)
  refine ⟨n,hr,?_,hf⟩
  intro f k
  have he := ht (offset k) (offset_lt _) f.val f.isLt
  have hv := hx (number k) (unrank f)
  have heq : offset (unrank f) = f.val := congrArg Fin.val (number_unrank f)
  rw [Nat.add_assoc, he]
  simp only [numbered, unrank_number] at hv
  simpa only [numbered, exchange, heq, number, Nat.add_assoc] using hv

theorem slab_move_before {x : Fin F → Vec i d} {u N : ℕ}
    (hf : Frame 4 u N m n) (hp : 16 ≤ p) (hpre : p+F*i^d ≤ u)
    (hx : Slab m p x) : Slab n p x := by
  intro f
  apply (hx f).move
  intro j hj
  have h := block_lt f.isLt hj
  exact hf.high (by omega) (.inl (by omega))

end Word3.Stream
