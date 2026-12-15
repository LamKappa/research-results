import Evidence.Tariff

namespace Evidence.Band
open RealT4 RealT4.AP MinPlus
noncomputable section

theorem combinePrice {u n a b c : ℕ}
    (ha : a ≤ 10^12*n*(u+10)^22)
    (hb : b ≤ 12*10^15*n*(u+10)^22)
    (hc : c ≤ 100*n*cellLimit u) : a+b+c ≤ perPage n u := by
  have h : (u+10)^6 ≤ (u+10)^22 := Nat.pow_le_pow_right (by omega) (by decide)
  have h' := Nat.mul_le_mul_left (100*n*10^24) h
  unfold cellLimit at hc
  rw [← Nat.mul_assoc] at hc
  have hh := hc.trans h'
  unfold perPage
  rw [Nat.mul_assoc (10^12)] at ha
  rw [Nat.mul_assoc (12*10^15)] at hb
  rw [show 100*n*10^24 = (100*10^24)*n by ring,Nat.mul_assoc (100*10^24)] at hh
  rw [Nat.mul_assoc (10^28)]
  omega

variable {u n D : ℕ} {T : Factory} {X : List Left} {Y : List Right} {Q : List Ask}

theorem price_page (hT : Priced T) (hu : UnitRecords u X Y Q)
    (hx : X.length=n) (hy : Y.length=4*n) (hq : Q.length=n)
    (hd : 0<D) (hD : D≤n) :
    (page T u D Q.length X Y (tag Q)).cost ≤ perPage n u := by
  let a := PrimeSetup.run (n/D)
  let p := a.val.1
  let g := (a.val.2 : ZMod p)
  let inst : Fact p.Prime := ⟨(PrimeSetup.correct (n/D)).1⟩
  have hr : 0 < n/D := Nat.div_pos hD hd
  have hs : n/D ≤ n := Nat.div_le_self _ _
  have hn : n ≤ 2^u := hq ▸ hu.ok.ql
  have hp : p ≤ 4*(n/D) := PrimeSetup.short hr
  have hp' : p ≤ 2^(u+2) := by rw [pow_add]; omega
  have h₁ := setupprice hr hs hn
  have hf := hT p g u hp'
  have h₂ := transformprice hd hp hf.2
  have h₃ := pagescan (show 1≤n by omega) hd hD rfl (show p-1 ≤ 4*(n/D) by omega)
  have hw : width u (T p g).span ≤ 3000*(u+10)^2 := by
    have h := Nat.mul_le_mul_right (u+3) (show 2*(T p g).span+10 ≤ 2*(1024*(u+5)+4)+10 by
      have := hf.1; omega)
    unfold width
    nlinarith only [h,Nat.zero_le u,Nat.zero_le (u^2)]
  rw [hq]
  let dir := lookup (AP.depth u) (p-1) (directory (AP.depth u) (nameList D (tag Q)))
  change a.cost + (pass (T p g) u D dir X Y (tag Q)).cost ≤ _
  apply (Nat.add_le_add_left (pass_cost (T p g) u D dir X Y (tag Q)) a.cost).trans
  rw [← Nat.add_assoc]
  rw [hx,hy,tag_length,hq]
  exact combinePrice h₁ h₂ (Nat.mul_le_mul h₃ (visit_le hw))

theorem scans_sum (l : ℕ) (f : ℕ → ℕ) (b : ℕ) (h : ∀ i < l, f i ≤ b) :
    ((List.range l).map f).sum ≤ l*b := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Nat.succ_mul]
    simp only [List.map_singleton,List.sum_singleton]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h l (Nat.lt_succ_self l))

theorem final_scan (hn : 0<n) (h : levels n ≤ u+1) :
    (50+n*(203+AP.depth u*260)+8*n+levels n+10)*visit u 0 ≤ perPage n u := by
  have h₁ : 50+n*(203+AP.depth u*260)+8*n+levels n+10 ≤ 5000*n*(u+10) := by
    unfold AP.depth
    nlinarith only [h,hn,Nat.le_mul_of_pos_left u hn,Nat.zero_le u]
  have h₂ := visit_le (u:=u) (b:=0) (Nat.zero_le _)
  apply (Nat.mul_le_mul h₁ h₂).trans
  unfold cellLimit perPage
  rw [show 5000*n*(u+10)*(10^24*(u+10)^6) = (5000*10^24)*n*(u+10)^7 by ring]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide))
    (Nat.pow_le_pow_right (by omega) (by decide))

end
end Evidence.Band
