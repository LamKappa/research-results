import Word3.ColumnFetch

namespace Word3.Columns
open Word3.Ram Word3.Kron Word3.Zero Word3.Zero.Low

variable {I m n : Store} {s w r D count col i p k j : ℕ}

structure RowRegs (D count i col p : ℕ) (m : Store) : Prop where
  stride : m 15 = (count : ℤ)
  one : m 17 = 1
  atoms : m 20 = (↑(6*D : ℕ))
  index : m 21 = (i : ℤ)
  column : m 22 = (col : ℤ)
  output : m 23 = (p : ℤ)
  zero : m 25 = 0

theorem row_run {xs : List ℤ} (hd : 0 < D) (hsize : xs.length = (6*D)^j)
    (hslot : base ≤ p) (hsep : p+1+2*xs.length ≤ col) (hs : col+xs.length*count ≤ s)
    (hw : s ≤ w) (hi : i < count) (h : RowRegs D count i col p m)
    (hfit : Fits w m) (hx : Stripe m col count i xs) :
    ∃ n, Run I r s w (row j) m n (58+17*j+141*(6*D)^j) ∧
      RowRegs D count i (col+xs.length*count) (p+1+2*xs.length) n ∧
      Packet.Has n p ((xs.length : ℤ) :: Emit.raw xs) ∧ Guard p (p+1+2*xs.length) m n := by
  have hlo : 64 ≤ p := hslot
  have hk : xs.length ≤ w := by omega
  let x := Ram.set m 24 1
  have r₁ : Run I r s w (.atom (.const 24 1)) m x 16 :=
    run_const (by omega) (by change 1 ≤ w; omega)
  obtain ⟨y,r₂,hy,hfy⟩ := repeat_run (I := I) (r := r) (s := s) (w := w)
    (m := x) (a := 24) (b := 20) (u := 1) (k := j) (p := 6*D)
    (by omega) (by omega) (by decide) (set_same _ _ _)
    ((set_ne _ _ (by decide : 20 ≠ 24)).trans h.atoms) (by
      intro t ht
      rw [Nat.one_mul]
      exact (Nat.pow_le_pow_right (by omega) ht).trans (hsize ▸ hk))
  rw [Nat.one_mul,← hsize] at hy
  have hkeep (l : ℕ) (hl : l ≠ 24) : y l = m l := (hfy _ hl).trans (set_ne _ _ hl)
  let z := Ram.set y p (xs.length : ℤ)
  let u := Ram.set z 23 (↑(p+1 : ℕ))
  have r₃ : Run I r s w (.atom (.store 23 24)) y z 16 :=
    run_store (by omega) (by omega) (by omega : p < s)
      ((hkeep _ (by decide)).trans h.output) hy (by rwa [Int.natAbs_natCast])
  have hz (l : ℕ) (hl : l ≠ 24) (hj : l ≠ p) : z l = m l :=
    (set_ne _ _ hj).trans (hkeep _ hl)
  have r₄ : Run I r s w (.atom (.bin 23 .add 23 17)) z u 16 :=
    run_bin _ (by omega) (by omega) (by omega) (by
      rw [Op.eval,hz _ (by decide) (by omega),hz _ (by decide) (by omega),h.output,h.one]
      omega) (by rw [Int.natAbs_natCast]; omega)
  have hline : Run I r s w (line [.store 23 24,.bin 23 .add 23 17]) y u 35 :=
    .seq r₃ (.seq r₄ .skip)
  have hf : Guard p (p+1) m u := by
    intro l hl
    unfold stable base at hl
    exact (set_ne _ _ (by omega : l ≠ 23)).trans (hz _ (by omega) (by omega))
  have hreg : FetchRegs count i col (p+1) xs.length u := by
    exact ⟨(hf.stable (.inl (by decide))).trans h.stride,
      (hf.stable (.inl (by decide))).trans h.one,
      (hf.stable (.inl (by decide))).trans h.index,
      (set_ne _ _ (by decide : 22 ≠ 23)).trans ((hz _ (by decide) (by omega)).trans h.column),
      set_same _ _ _, (set_ne _ _ (by decide : 24 ≠ 23)).trans
        ((set_ne _ _ (by omega : 24 ≠ p)).trans hy),
      (hf.stable (.inr (.inl rfl))).trans h.zero⟩
  have hrun := Run.seq r₁ (Run.seq r₂ hline)
  have hu := hrun.safe hfit
  obtain ⟨v,hr,hcol,hptr,hdata,hg⟩ := fetch_loop (I := I) (r := r)
    (by unfold base; omega : base ≤ p+1) hsep hs hw hi hk hreg hu
    (hx.move fun k _ => hf.high (by unfold base; omega) (by omega))
  have hfull := Run.seq r₁ (Run.seq r₂ (Run.seq hline hr))
  have hframe := hf.next hg (by omega) (by omega)
  rw [show 58+17*j+141*(6*D)^j =
    16+((17*j+1)+(35+(141*xs.length+3)+1)+1)+1 by omega]
  refine ⟨v,hfull,⟨(hframe.stable (.inl (by decide))).trans h.stride,
    (hframe.stable (.inl (by decide))).trans h.one,
    (hframe.stable (.inl (by decide))).trans h.atoms,
    (hframe.stable (.inl (by decide))).trans h.index,hcol,hptr,
    (hframe.stable (.inr (.inl rfl))).trans h.zero⟩,⟨?_,hdata⟩,hframe⟩
  exact (hg p (.inr ⟨hslot,.inl (by omega)⟩)).trans
    ((set_ne _ _ (by omega : p ≠ 23)).trans (set_same _ _ _))

theorem group_run {js : List ℕ} {rs : Rows} (hd : 0 < D) (hal : Emit.aligned D k js rs)
    (hslot : base ≤ p) (hsep : p+(Emit.tape rs).length ≤ col)
    (hs : col+rs.flatten.length*count ≤ s) (hw : s ≤ w) (hi : i < count)
    (h : RowRegs D count i col p m) (hfit : Fits w m) (hx : Stripe m col count i rs.flatten) :
    ∃ n, Run I r s w (group js) m n (groupTime D js) ∧
      RowRegs D count i (col+rs.flatten.length*count) (p+(Emit.tape rs).length) n ∧
      Packet.Has n p (Emit.tape rs) ∧ Guard p (p+(Emit.tape rs).length) m n := by
  induction hal generalizing p col m with
  | nil => exact ⟨m,.skip,by simpa [Emit.tape] using h,trivial,Guard.refl _ _ _⟩
  | @cons j xs js rs hpair _ ih =>
    have ht : Emit.tape (xs :: rs) = ((xs.length : ℤ)::Emit.raw xs) ++ Emit.tape rs := rfl
    have hlen : (Emit.tape (xs :: rs)).length = 1+2*xs.length+(Emit.tape rs).length := by
      rw [ht,List.length_append,List.length_cons,Emit.raw_length]
      omega
    rw [hlen] at hsep
    rw [List.flatten_cons,List.length_append,Nat.add_mul] at hs
    rw [List.flatten_cons] at hx
    obtain ⟨hx₁,hx₂⟩ := hx.split
    obtain ⟨x,r₁,h₁,hdata,hf⟩ := row_run (I := I) (r := r) (s := s) hd hpair.1 hslot
      (by omega) (by omega) hw hi h hfit hx₁
    have hh : base ≤ p+1+2*xs.length := by omega
    have htail := hx₂.move (n := x) (fun j _ => hf.high (by omega) (by omega))
    obtain ⟨y,r₂,h₂,htape,hg⟩ :=
      ih hh (by omega) (by omega) h₁ (r₁.safe hfit) htail
    have hct : col+(xs.length+rs.flatten.length)*count =
        col+xs.length*count+rs.flatten.length*count := by rw [Nat.add_mul,Nat.add_assoc]
    have hp' : p+(Emit.tape (xs :: rs)).length =
        p+1+2*xs.length+(Emit.tape rs).length := by rw [hlen];omega
    rw [List.flatten_cons,List.length_append,hct,hp']
    refine ⟨y,.seq r₁ r₂,h₂,?_,hf.next hg (by omega) (by omega)⟩
    rw [ht]
    apply Emit.has_concat
    · apply Emit.has_before hdata
      intro j hj hj'
      rw [List.length_cons,Emit.raw_length] at hj'
      exact hg _ (.inr ⟨by omega,.inl (by omega)⟩)
    · rw [List.length_cons, Emit.raw_length, show p+(2*xs.length+1) = p+1+2*xs.length by omega]
      exact htape

end Word3.Columns
