import Evidence.Assemble

/-! One single-prime computation. The matrices in the laws below are
not data arguments of any executable definition. -/
namespace Evidence.Band
open RealT4 RealT4.AP
noncomputable section

structure Transform (p : ℕ) where
  inv : Wide
  fwd : (ℕ → ZMod p) → ℕ → ZMod p
  span : ℕ
  fee : ℕ

structure Laws {p : ℕ} [Fact p.Prime] (g : ZMod p) (f : Transform p) (M : Matrix) : Prop where
  inv : Linear (p-1) M f.inv
  red : Reduced g (p-1) M
  bound : ∀ i < p-1, ∀ j < p-1, (M i j).natAbs ≤ (2*p)^f.span
  fwd : ∀ x i, i < p-1 → f.fwd x i = ∑ a ∈ Finset.range (p-1), g^(i*a)*x a

abbrev Results := Array (Array ℤ)

def result (a : Results) (i v : ℕ) := atD (atD a v #[]) i 0

variable {p : ℕ} [Fact p.Prime] {g : ZMod p} {M : Matrix}
  {f : Transform p} {u D : ℕ} {X : List Left} {Y : List Right} {Q : List Ask}

/-- Each slot uses two cycles of short signed coefficients. A single
forward vector transform handles every row in that slot. -/
def recoverRows (f : Transform p) (D : ℕ) (digs : Array ℤ) : Results :=
  let s := p-1
  table D fun v =>
    let x := table s (pairDigit p s D (fun e => atD digs e 0) v)
    let y := f.fwd (fun a => atD x a 0)
    table s (fun t => ((y t).val : ℤ))

theorem readRows (hf : Laws g f M) (hg : IsPrimitiveRoot g (p-1))
    (c : ℕ → ℤ) {v t : ℕ} (hv : v < D) (ht : t < p-1) :
    result (recoverRows f D (table (2*(p-1)*D) c)) t v =
      ((weigh (2*(p-1)*D) (point g D t v) c).val:ℤ) := by
  let s := p-1
  unfold result recoverRows
  rw [table_get hv,table_get ht,hf.fwd _ _ ht,fold_eq hg c t v hv]
  apply congrArg (fun a : ZMod p => (a.val:ℤ))
  apply Finset.sum_congr rfl; intro i hi
  have ha : i<s := Finset.mem_range.mp hi
  have h₁ : (s+i)*D+v < 2*s*D := by
    have hn := Nat.mul_le_mul_right D (show s+i < 2*s by omega)
    rw [Nat.succ_mul] at hn; omega
  have h₂ : i*D+v < 2*s*D :=
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_left i s)) _).trans_lt h₁
  rw [table_get ha,pairDigit,table_get h₁,table_get h₂]
  rfl

def compute (f : Transform p) (u D : ℕ) (r : ℕ → ℕ)
    (X : List Left) (Y : List Right) (Z : List Query) : Results :=
  let s := p-1
  let b := width u f.span
  let z := fillRegister f.inv (depth u) s D (b+1) r X Y Z
  let d := (Register.unpack b (2*s*D) z).toArray
  recoverRows f D d

theorem compute_ok (G : Group u (p-1) D X Y Q)
    (hf : Laws g f M) (hg : IsPrimitiveRoot g (p-1)) (hp : p ≤ 2^(u+2))
    {t : Query} (ht : t ∈ jobs D Q)
    (hr : 0 ≤ rawAnswer X Y (bare t) 0 ∧ rawAnswer X Y (bare t) 0 < p) :
    result (compute f u D (route u (p-1) D Q) X Y (jobs D Q))
      (route u (p-1) D Q t.1) (slotOf D t) = rawAnswer X Y (bare t) 0 := by
  let r := route u (p-1) D Q
  let c := digit (p-1) D r M X Y (jobs D Q)
  have hs : p-1 ≤ 2^(u+2) := by omega
  have hq : (jobs D Q).length ≤ 2^u :=
    (List.length_filter_le _ _).trans ((tag_length _).le.trans G.ok.ql)
  have hb : ∀ e < 2*(p-1)*D, (c e).natAbs < 2^(width u f.span) :=
    fun e _ => (digit_bound hf.bound (fun z hz => (active G hz).2.2) e).trans_lt
      (width_ok G.ok.xl G.ok.yl hq hs hp)
  obtain ⟨_,hv,hi⟩ := active G ht
  have he := Register.decode_ok (filled G hs hf.inv (width u f.span+1)) hb
  dsimp only [compute]
  rw [he]
  change result (recoverRows f D (table _ c)) _ _ = _
  rw [readRows hf hg c hv hi]
  unfold c r
  rw [recover G hf.red hg rfl ht, ZMod.val_intCast,Int.emod_eq_of_lt hr.1 hr.2]

end
end Evidence.Band
