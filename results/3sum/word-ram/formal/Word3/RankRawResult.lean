import Word3.RankRawBound

/-!
Projection contract on the original tape. For one carry, the program produces
the complete menu and the projection of every position on every menu row.
Both widths and both resource bounds refer to this same Run.
-/

namespace Word3.Rank.Raw
open Word3.Ram Word3.Carry DotRam BatchRam FieldRam ApplyRam
variable {p b κ d n h K : ℕ} [hp : Fact p.Prime] {x : Instance} {m : Store}

structure PositionRows (p b M K : ℕ) [Fact p.Prime] (x : Instance) (q : Pattern d)
    (out : Store) : Prop where
  left : ∀ (j : Fin (height p (d+1) K)) (i : Fin x.a),
    out (output p (d+1) K (total x)+j.val*total x+i.val) =
      ↑((menu p (d+1) K (atRow p (d+1) K j.val)) ((signedData p x b M q).x (x.A i))).val
  right : ∀ (j : Fin (height p (d+1) K)) (i : Fin x.b),
    out (output p (d+1) K (total x)+j.val*total x+(x.a+i.val)) =
      ↑((menu p (d+1) K (atRow p (d+1) K j.val)) ((signedData p x b M q).y (x.B i))).val
  target : ∀ (j : Fin (height p (d+1) K)) (i : Fin x.c),
    out (output p (d+1) K (total x)+j.val*total x+(x.a+x.b+i.val)) =
      ↑((menu p (d+1) K (atRow p (d+1) K j.val)) ((signedData p x b M q).z (x.C i))).val

theorem evaluated_positions {M : ℕ} {q : Pattern d}
    (he : Evaluated p K (d+1) x (allVectors p b M x q) m) : PositionRows p b M K x q m := by
  constructor
  · intro j i
    simpa only [allVectors,Fin.val_castAdd,Fin.append_left,Function.comp_apply] using
      he j (Fin.castAdd x.c (Fin.castAdd x.b i))
  · intro j i
    simpa only [allVectors,Fin.val_castAdd,Fin.val_natAdd,Fin.append_left,
      Fin.append_right,Function.comp_apply] using he j (Fin.castAdd x.c (Fin.natAdd x.a i))
  · intro j i
    simpa only [allVectors,Fin.val_natAdd,Fin.append_right,Function.comp_apply] using
      he j (Fin.natAdd (x.a+x.b) i)

theorem project_with_count (p K : ℕ) [Fact p.Prime] (hx : Admissible x n κ h)
    (hb : 2 ≤ b) (hprime : 4*b < p) (hc : Count b (4*n^κ) d)
    (q : Pattern d) (hm : m 0 = ↑(bits q)) :
    let W := (n+2)^wordFactor p b κ K
    let S := fullSpace p (d+1) K (total x)
    ∃ out t, Run (x.tape n) (inputWords n) S W (fullCode p b κ K) m out t ∧
      t ≤ statedTime p b κ K n ∧ S ≤ statedTime p b κ K n ∧
      S ≤ W ∧ inputWords n ≤ W ∧ (fullCode p b κ K).size ≤ W ∧
      (Fits W m → Fits W out) ∧ PositionRows p b (n^κ) K x q out ∧
      MatrixData out (dest p K)
        (fun j : Fin (height p (d+1) K) => wordVector p (d+1) K (atRow p (d+1) K j.val)) ∧
      ∀ i, S ≤ i → out i = m i := by
  obtain ⟨ht,hs,hcap,haddr,hp2,hsize⟩ := resources p b κ K d (total_le hx)
  have ht' := polylog_bound p K hb hc
  have hw := ht'.trans (short_time _ _ _ _ _)
  obtain ⟨hM,hbits,hr⟩ := short_inputs p K hb hc q
  obtain ⟨out,t,run,hcost,he,hmat,hframe⟩ := full_run hx q hb hprime (hp2.trans hw)
    hM hbits hr (hs.trans hw) le_rfl (hcap.trans hw) (haddr.trans hw) hc hm
  exact ⟨out,t,run,hcost.trans (ht.trans ht'),hs.trans ht',hs.trans hw,hr,hsize.trans hw,
    run.safe,evaluated_positions he,hmat,hframe⟩

theorem project_input (p K : ℕ) [Fact p.Prime] (hx : Admissible x n κ h)
    (hb : 2 ≤ b) (hprime : 4*b < p) (q : Pattern (digitIndex n κ b)) (hm : m 0 = ↑(bits q)) :
    let W := (n+2)^wordFactor p b κ K
    let S := fullSpace p (digitIndex n κ b+1) K (total x)
    ∃ out t, Run (x.tape n) (inputWords n) S W (fullCode p b κ K) m out t ∧
      t ≤ statedTime p b κ K n ∧ S ≤ statedTime p b κ K n ∧
      S ≤ W ∧ inputWords n ≤ W ∧ (fullCode p b κ K).size ≤ W ∧
      (Fits W m → Fits W out) ∧ PositionRows p b (n^κ) K x q out ∧
      (∀ i, S ≤ i → out i = m i) := by
  obtain ⟨out,t,run,ht,hs,hw,hr,hsize,hfits,hrows,_,hf⟩ :=
    project_with_count p K hx hb hprime (digit_count hb n κ) q hm
  exact ⟨out,t,run,ht,hs,hw,hr,hsize,hfits,hrows,hf⟩

end Word3.Rank.Raw
