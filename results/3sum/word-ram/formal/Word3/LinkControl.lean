import Word3.LinkPorts

/-! Calls use a fixed descriptor above the low scratch words. The
caller controls placement of the record table, linked slots and trie.
A second directory can coexist with the first one. -/
set_option autoImplicit false
namespace Word3.Probe.Link
open Ram Trie

variable {D : Device} {s B C d N i j z : ℕ} {code : ℕ → ℕ} {m n : Store} {t u : Directory}

def install (a : ℕ) :=
  Code.seq (moves (args a)) (.seq build (.atom (.copy (a+5) 1)))

def inspect (a : ℕ) (length : Bool) :=
  Code.seq (moves (ask a)) (.seq (readout length) (.atom (.copy (a+7) 5)))

def installTime (d N : ℕ) := price d N + 104
def inspectTime (d : ℕ) := countTime d + 104

variable {q : Spec}

theorem install_run (h : Valid q D) (init : Inputs q m) (fit : Fits D.limit m)
    (data : Batch.Installed m q.s q.N q.code label) :
    Achieves D (install q.a) m (installTime q.d q.N) fun y =>
      (∃ t, Opened q D t y) ∧ Fits D.limit y ∧
      ∀ j ≥ 18, j ≠ q.a+5 → j < q.C ∨ q.stop ≤ j → y j = m j := by
  obtain ⟨a,b,c,k,hu,hw⟩ := h.bounds
  obtain ⟨t₀,r₀,l₀,f₀⟩ := moves_run (D:=D) (args q.a) (by
    intro r hr
    simp only [args,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega) fit
  have hdata : Batch.Installed (moved m (args q.a)) q.s q.N q.code label := by
    intro i hi
    rw [args_frame _ _ _ (by omega),args_frame _ _ _ (by omega)]
    exact data _ hi
  obtain ⟨n,t₁,r₁,l₁,⟨⟨t,hidx,ar⟩,hl,hf⟩⟩ :=
    build_run h.region (initial_args h init) h.codes hdata
  let y := Ram.set n (q.a+5) (n 1)
  have f₁ := r₁.safe f₀
  have r₂ : Run D.input D.length D.words D.limit (.atom (.copy (q.a+5) 1)) n y 16 :=
    .atom ⟨by omega,by omega⟩ (f₁ _)
  have he (j : ℕ) (hj : 18 ≤ j) (hx : j ≠ q.a+5) (hv : j < q.C ∨ q.stop ≤ j) :
      y j = m j := by
    have hg : Outside q.C q.B q.d q.N j := by
      unfold Outside Batch.span past edge
      unfold Spec.stop endAt past edge at hv
      omega
    exact (set_ne _ _ hx).trans ((hf j hg).trans (args_frame _ _ _ hj))
  have reg (j : ℕ) (hi : q.a ≤ j) (hi' : j < q.a+5) := he j (by omega) (by omega) (.inl (by omega))
  have inp : Inputs q y :=
    ⟨(reg _ le_rfl (by omega)).trans init.source,
      (reg _ (by omega) (by omega)).trans init.count,
      (reg _ (by omega) (by omega)).trans init.link,
      (reg _ (by omega) (by omega)).trans init.root,
      (reg _ (by omega) (by omega)).trans init.depth⟩
  have ht : Placed D q.C q.B q.d q.N q.code t y :=
    ⟨h.region.ok,k,⟨by omega,h.extra,hw⟩,hidx.from h.region.lower
      (fun j hj => set_ne _ _ (by omega))⟩
  refine ⟨_,_,r₀.seq (r₁.seq r₂),?_,⟨t,inp,h,(set_same ..).trans ar.last,ht⟩,r₂.safe f₁,he⟩
  simp only [args,List.length_cons,List.length_nil] at l₀
  unfold installTime
  omega

theorem inspect_run (h : Opened q D t m) (fit : Fits D.limit m)
    (key : m (q.a+6) = z) (hz : z < 2^q.d) (length : Bool) :
    Achieves D (inspect q.a length) m (inspectTime q.d) fun y =>
      y (q.a+7) = (answer length (entries q.N q.code 0 z):ℤ) ∧
      Opened q D t y ∧ Fits D.limit y ∧
      ∀ j ≥ 18, j ≠ q.a+7 → y j = m j := by
  obtain ⟨a,b,c,k,hu,hw⟩ := h.room.bounds
  obtain ⟨t₀,r₀,l₀,f₀⟩ := moves_run (D:=D) (ask q.a) (by
    intro r hr
    simp only [ask,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> dsimp <;> omega) fit
  have ht : Placed D q.C q.B q.d q.N q.code t (moved m (ask q.a)) :=
    h.placed.lift (fun j hj _ => ask_frame _ _ j (by omega))
  have hs := fit (q.a+6)
  rw [key,Int.natAbs_natCast] at hs
  obtain ⟨n,t₁,r₁,l₁,h5,_,_,ho⟩ := readout_run ht (query_args h key) hz hs length
  let y := Ram.set n (q.a+7) (n 5)
  have f₁ := r₁.safe f₀
  have r₂ : Run D.input D.length D.words D.limit (.atom (.copy (q.a+7) 5)) n y 16 :=
    .atom ⟨by omega,by omega⟩ (f₁ _)
  have he (j : ℕ) (hj : 18 ≤ j) (hx : j ≠ q.a+7) : y j = m j :=
    (set_ne _ _ hx).trans ((ho j (by omega)).trans (ask_frame _ _ j hj))
  have hp : Preserves q m y :=
    ⟨fun j hj hk => he j (by omega) (by omega),fun j hj _ => he j (by omega) (by omega)⟩
  refine ⟨_,_,r₀.seq (r₁.seq r₂),?_,(set_same ..).trans h5,h.keep hp,r₂.safe f₁,he⟩
  simp only [ask,List.length_cons,List.length_nil] at l₀
  unfold inspectTime
  omega

end Word3.Probe.Link
