import Word3.RankBinBuild

/-! B-score contribution for a single coordinate set, on compact labels.
The type vector is supplied by the coordinate reader. -/

namespace Word3.Rank.BinData
open Finset Partition Packed Word3.Ram
variable {A : Type} [DecidableEq A] {p d k s w b i j c : ℕ} [hp : Fact p.Prime]
variable {xs : List A} {key : A → ℕ} {x : A → Dig p d} {m : Store}

def code (p k : ℕ) [Fact p.Prime] : Code :=
  .seq (Partition.program (p^k)) (.seq (head (width p k)) (bucketCode p k))

def price (p k N : ℕ) := Partition.price (p^k) N + (67 + Terms.ticks N ((p^k)^k) k + 1) + 1
def limit (p k N : ℕ) := N * ((p^k)^k * (N+1)^k)

def Protected (m u : Store) (b Q N : ℕ) : Prop :=
  preserve m u ∧ ∀ t, 22 ≤ t → (t < 37 ∨ 45 ≤ t) →
    (t < b ∨ endAt b Q N ≤ t) → u t = m t

theorem price_eq (p k N : ℕ) :
    price p k N = N * (54*p^k + 329 + (p^k)^k*(k*68+34)+39) + 198 := by
  unfold price Partition.price Terms.ticks
  ring

theorem one (I : Store) (r : ℕ) (hs : s ≤ w) (hwidth : width p k ≤ w)
    (hi : 22 ≤ i) (hj : 22 ≤ j) (hi' : i+xs.length ≤ b) (hj' : j+xs.length ≤ b)
    (hb : 45 ≤ b) (hspace : endAt b (p^k) xs.length ≤ s)
    (hN : xs.length^2 ≤ w) (nd : xs.Nodup)
    (kx : ∀ a ∈ xs, key a < xs.length) (z : Frame d k)
    (xData : data m i xs key)
    (yData : data m j xs (fun u => pack (project z (x u))))
    (init : Input m b i j xs.length 0)
    (m₁ : m 35 = b) (m₂ : m 36 = xs.length) (mc : m 41 = c)
    (hH : xs.length+1 ≤ w) (hpow : (xs.length+1)^k ≤ w)
    (hc : c + limit p k xs.length ≤ w) :
    ∃ out t, Run I r s w (code p k) m out t ∧ t ≤ price p k xs.length ∧
      out 41 = ↑(c+contribution xs.toFinset x key xs.length z) ∧
      Protected m out b (p^k) xs.length := by
  let N := xs.length
  have hQ : p^k ≤ w := by unfold width at hwidth;omega
  obtain ⟨v,R,rr,ht,hf,hg⟩ := materialize (Q := p^k) I r hs hQ hi hj hi' hj'
    hb hspace hN nd kx (fun _ _ => pack_lt _) xData yData init
  have hcap : b+2*(N*p^k) ≤ s := (Nat.le_add_right _ _).trans hspace
  have hv35 : v 35 = b := (hg 35 (by decide) (by omega)).trans m₁
  have hv36 : v 36 = N := (hg 36 (by decide) (by omega)).trans m₂
  have hv41 : v 41 = c := (hg 41 (by decide) (by omega)).trans mc
  obtain ⟨u,r₀,h₀,h₁,h₂,h₃,he⟩ := head_run I r hs hv35 hv36 hb (by omega)
    (by unfold N;omega) hwidth
  have ht' : stored u b (N*p^k) xs.toFinset
      (joint (p^k) key (fun u => pack (project z (x u)))) R := by
    intro a ha
    obtain ⟨c₀,r₁⟩ := ht a ha
    exact ⟨(he _ (Or.inr (by unfold slot;omega))).trans c₀,
      fun h => (he _ (Or.inr (by unfold slot;omega))).trans (r₁ h)⟩
  have bins := bins_of_stored z ht' (List.toFinset_card_le _) hb hcap h₀ h₁ h₂ h₃
  have budget : c + N*((Fintype.card (Dig p k))^k*(N+1)^k) ≤ w := by
    rw [source_type_count]
    exact hc
  obtain ⟨out,t,rt,hcost,keep,value⟩ := Terms.sweep_histograms I r hs bins
    (Terms.digitEnum p k) (score p k) score_bit (by omega) hH hpow
    (by unfold N;omega) ((he 41 (by decide)).trans hv41) budget
  rw [source_type_count] at hcost
  refine ⟨_,_,.seq rr (.seq r₀ rt),?_,value,?_,?_⟩
  · unfold price
    unfold N at *
    omega
  · intro a ha ha'
    exact (keep _ (by omega)).trans ((he _ (by omega)).trans (hf _ ha ha'))
  · intro a ha ha' hfar
    exact (keep _ ha').trans ((he _ (by omega)).trans (hg _ ha hfar))

end Word3.Rank.BinData
