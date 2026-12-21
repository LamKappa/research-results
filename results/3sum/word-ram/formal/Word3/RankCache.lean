import Word3.RankStable

namespace Word3.Rank.Deploy
open Word3.Ram FieldRam
variable {p k s w : ℕ} [hp : Fact p.Prime] {J : Job p k} {m u : Store}

namespace Job

theorem Cache.move (h : J.Cache m) (valid : J.Valid) (region : J.Regions s w)
    (e : J.preserve m u) : J.Cache u := by
  have hgiven := Given.move valid h.inputs e.inputs
  refine ⟨hgiven,hgiven.2,?_,?_,h.projections.move region
    (fun i hi hj => e i (by unfold retainedSlot;omega))⟩
  · obtain ⟨n,a,b,c,d,b₀,k₀,p₀,o₀,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.saved
    constructor <;> apply Eq.trans (e _ (by unfold retainedSlot;omega)) <;> assumption
  · obtain ⟨r,n,t,i₁,p₁,a,i₂,p₂,b,i₃,p₃,c,d,o⟩ := h.directory
    constructor <;> apply Eq.trans (e _ (by unfold retainedSlot;omega)) <;> assumption

theorem preserved_above (reg : J.Regions s w) {i : ℕ} (hi : J.retainedSlot i) :
    ((22 ≤ i ∧ i < 34) ∨ i=45 ∨ i=49 ∨ 60+k ≤ i) ∧ i < J.ids := by
  have := reg.order
  unfold retainedSlot inputSlot at hi
  omega

theorem input_slot (reg : J.Regions s w) {i : ℕ} (hi : J.inputSlot i) :
    header k ≤ i ∧ i < J.B ∧ (i < header k+15 ∨ header k+18 < i) ∧ stableHeader k i := by
  have := reg.order
  unfold inputSlot at hi
  unfold stableHeader
  omega

theorem Directory.move (h : J.Directory m) (e : ∀ i, 22 ≤ i → i ≤ 49 → u i = m i) :
    J.Directory u := by
  obtain ⟨r,n,t,i₁,p₁,a,i₂,p₂,b,i₃,p₃,c,d,o⟩ := h
  constructor <;> apply Eq.trans (e _ (by decide) (by decide)) <;> assumption

end Job

def cacheCode (p b κ k : ℕ) [Fact p.Prime] : Code :=
  .seq (launch p b κ k) <|
    .seq (block (lengths k)) <|
    .seq readFields <|
    .seq (block (relocateFields p k)) <|
    .seq (block (place k)) (block (storeHeader k))

def cacheTime (J : Job p k) := launchTicks p J.b J.κ k J.n + 960

theorem cache_run (valid : J.Valid) (fits : J.Fits s w)
    (hin : J.Given m) (hm : Fits w m) :
    ∃ out t, Run (J.x.tape J.n) (inputWords J.n) s w (cacheCode p J.b J.κ k) m out t ∧
      t ≤ cacheTime J ∧ J.Cache out ∧ J.unchanged m out ∧
      (∀ i, J.ids ≤ i → out i = m i) ∧ Fits w out := by
  let I := J.x.tape J.n
  let r := inputWords J.n
  have region := fits.regions valid
  have ord := region.order
  have rawEnd := region.rawEnd
  have hh := region.re
  obtain ⟨u,t,call,cost,h₀,layout,data,g₀,_⟩ :=
    launch_run valid.admissible valid.base valid.prime valid.count hin.1
      (show J.B+rawSize p J.d k J.x ≤ s by omega) fits.width fits.raw hm
  obtain ⟨v,rv,hlen,hzero,fv⟩ := length_run valid (show header k+18 < s by omega)
    fits.width (by omega) u
  have hview : Word3.Ram.Relocate.view J.B v = Word3.Ram.Relocate.view J.B u :=
    funext fun i => fv (J.B+i) (by omega) (by omega)
  have l' : Raw.metadata p J.dim (2*k) J.total (Word3.Ram.Relocate.view J.B v) := by
    rw [hview];exact layout
  obtain ⟨a,ra,hra,fa⟩ := fields_run I r region (hzero.trans h₀) l'
  obtain ⟨b,rb,hrb,fb⟩ := relocate_run I r region hra
  have old (i) (hi : header k ≤ i) : b i = v i :=
    (fb _ (by omega)).trans (fa _ (by omega))
  have hin' : J.unchanged m b := by
    intro i hi
    obtain ⟨hl,hu,hfar,_⟩ := Job.input_slot region hi
    exact (old _ hl).trans ((fv _ (by omega) hfar).trans (g₀ _ (by omega) (Or.inl hu)))
  have hb : Lengths J b :=
    ⟨(old _ (by omega)).trans hlen.n,(old _ (by omega)).trans hlen.a,
      (old _ (by omega)).trans hlen.b,(old _ (by omega)).trans hlen.c⟩
  obtain ⟨c,rc,hdir,hc₀,hc₃,fc⟩ :=
    place_run I r region (Job.Given.move valid hin hin') hrb hb
  have hc : Lengths J c :=
    ⟨(fc _ (by omega)).trans hb.n,(fc _ (by omega)).trans hb.a,
      (fc _ (by omega)).trans hb.b,(fc _ (by omega)).trans hb.c⟩
  obtain ⟨out,rd,hsaved,fd⟩ := header_run I r region hdir hc hc₀ hc₃
  have run := Run.seq call <| Run.seq rv <| Run.seq ra <| Run.seq rb <| Run.seq rc rd
  have hdata := Job.of_raw (J := J) data
  have high (i) (hi : J.B ≤ i) : out i = u i :=
    (fd _ (by unfold stableHeader;omega)).trans ((fc _ (by omega)).trans
      ((old _ (by omega)).trans (fv _ (by omega) (by omega))))
  have unchanged : J.unchanged m out := by
    intro i hi
    obtain ⟨hl,_,_,hfar⟩ := Job.input_slot region hi
    exact (fd _ hfar).trans ((fc _ (by omega)).trans (hin' _ hi))
  have given := Job.Given.move valid hin unchanged
  refine ⟨out,_,run,?_,⟨given,given.2,hsaved,
    hdir.move (fun _ hi hu => fd _ (by unfold stableHeader;omega)),
    hdata.move region (fun i hi _ => high i hi)⟩,unchanged,?_,run.safe hm⟩
  · unfold cacheTime
    omega
  intro i hi
  exact (high _ (by omega)).trans (g₀ _ (by omega) (Or.inr (rawEnd.trans hi)))

end Word3.Rank.Deploy
