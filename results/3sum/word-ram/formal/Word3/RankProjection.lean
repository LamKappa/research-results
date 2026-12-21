import Word3.RankApplyBounds

/-!
Complete preparation and all candidate projections from a stored matrix
of input digit vectors. This is a subroutine-level contract. The caller
must populate the input segment and pay for the subsequent grouped scores.
-/

namespace Word3.Rank.ApplyRam
open FieldRam BatchRam DotRam Word3.Ram
variable {p d K n b κ : ℕ} [hp : Fact p.Prime] {m : Store}

def timeBound (p K κ n : ℕ) [Fact p.Prime] :=
  (n+1)*(coefficient p K κ*(Nat.clog 2 (n+2)+1))^(degree p K)

theorem project (p K : ℕ) [Fact p.Prime] (I : Store) (r : ℕ)
    (xs : Fin n → Dig p (d+1)) (hb : 2 ≤ b) (hd : b^d ≤ 4*n^κ)
    (hm : m 0 = ↑(d+1)) (hn : m (space p (d+1) K) = n)
    (hx : MatrixData m (source p (d+1) K) xs) :
    let W := (n+2)^wordExponent p K κ
    let S := words p (d+1) K n
    ∃ out ticks, Run I r S W (program p K) m out ticks ∧
      ticks ≤ timeBound p K κ n ∧ S ≤ timeBound p K κ n ∧ S ≤ W ∧
      (program p K).size ≤ W ∧ (Fits W m → Fits W out) ∧
      (∀ j : Fin (height p (d+1) K), ∀ i : Fin n,
        out (output p (d+1) K n + j.val*n + i.val) =
          ↑((menu p (d+1) K (atRow p (d+1) K j.val)) (xs i)).val) ∧
      (∀ i, space p (d+1) K ≤ i → (i < output p (d+1) K n ∨ S ≤ i) → out i = m i) ∧
      MatrixData out (dest p K)
        (fun j : Fin (height p (d+1) K) => wordVector p (d+1) K (atRow p (d+1) K j.val)) := by
  obtain ⟨ht,hs,hc,hp',hcode⟩ := bounds p (d+1) K n
  have hw := short (p := p) K hb hd
  have hpoly := polylog (p := p) K hb hd
  obtain ⟨out,t,hr,hcost,he,hf,hy⟩ :=
    run I r xs (Nat.succ_pos _) le_rfl (hs.trans hw) (hc.trans hw) (hp'.trans hw) hm hn hx
  exact ⟨out,t,hr,hcost.trans (ht.trans hpoly),hs.trans hpoly,hs.trans hw,
    hcode.trans hw,hr.safe,he,hf,hy⟩

end Word3.Rank.ApplyRam
