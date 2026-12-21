import Word3.LinkMaterial

/-! The record loop needs only the row count and the source address.
A literal generator computes each key once before insertion. The loop
is valid for empty tables and preserves the caller's high data. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

variable {A : Type} {S : Array A} {R T : Spec} {P : Store → Prop} {f : ℕ}

variable {q : Spec} {body : Code} {fee : ℕ}

theorem fill_loop (v : Valid q D) (he : q.a=24 ∨ q.a=32)
    (hf : 44 ≤ f) (lo : f ≤ q.s) (loc : Local f q.s q.stop P)
    (make : ∀ i < q.N, Produce P D f body fee i (q.code i))
    (hi : i ≤ q.N) (ha : m q.a = q.s) (hx : m 18 = i)
    (fit : Fits D.limit m) (hp : P m) :
    Achieves D (sweep (fillBody q.a body)) m (3+i*(fee+473)) fun n =>
      Batch.Installed n q.s i q.code label ∧ PreserveRange f q.s (q.s+2*i) m n ∧
      n 18 = 0 ∧ Fits D.limit n := by
  obtain ⟨_,_,hr,hs,hb,hw⟩ := v.bounds
  have hc : q.s+2*q.N ≤ q.stop := by unfold Spec.stop endAt past edge;omega
  induction i generalizing m with
  | zero =>
    have hz : m 18 = 0 := hx
    exact ⟨_,_,.stop (by omega) hz,by simp,fun _ h => by omega,
      ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩,hz,fit⟩
  | succ i ih =>
    obtain ⟨x,t₀,r₀,c₀,e₀⟩ := (tmp.dec_ok (D:=D) (i:=18)
      (by omega) (.inr (by decide)) (by simp [tmp,Temp.span];omega)
      hx (by omega)).exec
    have h18 : x 18 = i := (e₀ _ (.inr (by decide))).trans (set_same ..)
    have k0 (j : ℕ) (hj : 19 ≤ j) : x j=m j :=
      (e₀ _ (.inr (by change 16 ≤ _;omega))).trans (set_ne _ _ (by omega))
    have px : P x := loc m x hp fun _ hj _ => k0 _ (by omega)
    obtain ⟨y,t₁,r₁,c₁,hy,sy⟩ := make i hi x px (r₀.safe fit) h18
    have a1 : y q.a=q.s := (sy.1 _ (by omega) (by omega) (by omega)).trans
      ((k0 _ (by omega)).trans ha)
    have a2 : y 18=i := (sy.1 _ le_rfl (by decide) (by decide)).trans h18
    obtain ⟨z,t₂,r₂,c₂,hk,hl,sz⟩ :=
      record_run v (hf.trans lo) hi a1 a2 hy
    have a3 : z q.a=q.s := (sz _ (by omega) (.inl (by omega))).trans a1
    have a4 : z 18=i := (sz _ (by decide) (.inl (by omega))).trans a2
    have keep (j : ℕ) (hj : 19 ≤ j) (h : j < 40 ∨ f ≤ j)
        (e : j < q.s+2*i ∨ q.s+2*i+1 < j) : z j=m j := by
      rw [sz j (by omega) e]
      rcases h with h|h
      · exact (sy.1 _ (by omega) h (by omega)).trans (k0 _ hj)
      · exact (sy.2 _ h).trans (k0 _ hj)
    have pz := loc m z hp (fun j hj h => keep j (by omega) (.inr hj) (by omega))
    obtain ⟨u,t₃,r₃,c₃,rows,⟨e1,e2⟩,hu,fu⟩ :=
      ih (by omega) a3 a4 (r₂.safe (r₁.safe (r₀.safe fit))) pz
    refine ⟨u,_,.next (by omega) (by omega) (.seq r₀ (r₁.seq r₂)) r₃,?_,?_,⟨?_,?_⟩,hu,fu⟩
    · rw [Nat.succ_mul]
      omega
    · intro j hj
      by_cases h : j < i
      · exact rows j h
      · have : j=i := by omega
        subst j
        exact ⟨(e2 _ (by omega) (.inr le_rfl)).trans hk,
          (e2 _ (by omega) (.inr (by omega))).trans hl⟩
    · exact fun j hj ht => (e1 _ hj ht).trans (keep _ hj (.inl ht) (.inl (by omega)))
    · exact fun j hj ht => (e2 _ hj (by omega)).trans (keep _ (by omega) (.inr hj) (by omega))

theorem fill_run (v : Valid q D) (he : q.a=24 ∨ q.a=32)
    (hf : 44 ≤ f) (lo : f ≤ q.s) (loc : Local f q.s q.stop P)
    (make : ∀ i < q.N, Produce P D f body fee i (q.code i))
    (a : Inputs q m) (fit : Fits D.limit m) (hp : P m) :
    Achieves D (fill q.a body) m (fillTime q.N fee) fun n =>
      Batch.Installed n q.s q.N q.code label ∧ Inputs q n ∧
      PreserveRange f q.s (q.s+2*q.N) m n ∧ n 18 = 0 ∧ Fits D.limit n := by
  obtain ⟨_,_,hr,hs,hb,_⟩ := v.bounds
  let x := Ram.set m 18 (m (q.a+1))
  have hx : Run D.input D.length D.words D.limit (.atom (.copy 18 (q.a+1))) m x 16 :=
    .atom ⟨by omega,by omega⟩ (fit _)
  have px : P x := loc m x hp (fun _ _ _ => set_ne _ _ (by omega))
  have ha : x q.a = q.s := (set_ne _ _ (by omega : q.a ≠ 18)).trans a.source
  have hc : x 18 = q.N := (set_same ..).trans a.count
  obtain ⟨n,t,r,h,rows,⟨lo',hi⟩,hn,fn'⟩ := fill_loop v he hf lo loc make le_rfl ha hc (hx.safe fit) px
  have e (j : ℕ) (hj : 19 ≤ j) (ht : j < 40) := (lo' _ hj ht).trans (set_ne _ _ (by omega))
  refine ⟨_,_,hx.seq r,by unfold fillTime;omega,rows,?_,⟨e,?_⟩,hn,fn'⟩
  · exact ⟨(e _ (by omega) (by omega)).trans a.source,(e _ (by omega) (by omega)).trans a.count,
      (e _ (by omega) (by omega)).trans a.link,(e _ (by omega) (by omega)).trans a.root,
      (e _ (by omega) (by omega)).trans a.depth⟩
  · exact fun _ hj ht => (hi _ hj ht).trans (set_ne _ _ (by omega))

end Word3.Probe.Link
