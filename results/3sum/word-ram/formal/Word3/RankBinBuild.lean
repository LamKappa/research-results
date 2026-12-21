import Word3.RankBinData

/-! Materialize the histogram for one coordinate set and initialize the
fixed-term sweep without recomputing its counts. -/

namespace Word3.Rank.BinData
open Word3.Ram DotRam Finset Partition Packed
variable {A : Type} [DecidableEq A] {s w b i j N Q : ℕ} {m u : Store}
variable {xs : List A} {key y : A → ℕ}

theorem materialize (I : Store) (r : ℕ) (hs : s ≤ w) (hQ : Q ≤ w)
    (hi : 22 ≤ i) (hj : 22 ≤ j) (hi' : i+xs.length ≤ b) (hj' : j+xs.length ≤ b)
    (hb : 45 ≤ b) (hspace : endAt b Q xs.length ≤ s)
    (hc : xs.length^2 ≤ w) (nd : xs.Nodup)
    (kx : ∀ a ∈ xs, key a < xs.length) (ky : ∀ a ∈ xs, y a < Q)
    (xData : data m i xs key) (yData : data m j xs y) (init : Input m b i j xs.length 0) :
    ∃ out R, Run I r s w (Partition.program Q) m out (price Q xs.length) ∧
      stored out b (xs.length*Q) xs.toFinset (joint Q key y) R ∧
      preserve m out ∧ ∀ t, 22 ≤ t → (t<b ∨ endAt b Q xs.length ≤ t) → out t = m t := by
  let N := xs.length
  let k := joint Q key y
  let O := outBase b Q N
  have cap : O+N ≤ s := hspace
  have h₀ : b+2*(N*Q) ≤ s := le_trans (Nat.le_add_right _ _) cap
  obtain ⟨v,rv,reg,empty,pr,fv⟩ := start_run I r hs (by omega : 22 ≤ b) hQ h₀ init
  have x' : data v i xs key := data_move xData (fun t ht ht' => fv t (by omega) (by omega))
  have y' : data v j xs y := data_move yData (fun t ht ht' => fv t (by omega) (by omega))
  have hzero : aScore ∅ k = 0 := by simp [aScore,collisions]
  have reg' : Reg v Q b i j N O (0+aScore ∅ k) := by rw [hzero,Nat.add_zero];exact reg
  have rep : Reps ((∅ : Finset A).image k) (fun _ => 0) N N :=
    ⟨fun _ h => by simp at h,fun _ h => by simp at h⟩
  have htab : stored v b (N*Q) ∅ k (fun _ => 0) := by
    intro t ht
    exact ⟨by simpa [freq,fiber] using empty t ht,fun h => by simp at h⟩
  obtain ⟨out,R,rr,_,_,_,_,state,pres,high⟩ :=
    Partition.sweep I r hs hi hj hi' hj' (by omega : 22 ≤ b) le_rfl cap (by simp [N])
      (by omega) (by simpa using hc : 0+N^2 ≤ w) (by simp) nd kx ky x' y' reg' htab rep
  rw [empty_union] at state
  refine ⟨out,R,?_,state,pr.trans pres,?_⟩
  · rw [price,Nat.mul_comm 54,Nat.mul_comm 329, show xs.length*Q*54 + xs.length*329 + 126 =
        xs.length*Q*54+122+(xs.length*329+3)+1 by omega]
    exact .seq rv rr
  intro t ht h
  have hh : t < b ∨ O + N ≤ t := h
  have hh' : t < b ∨ b + 2*(N*Q) ≤ t := by unfold O outBase at hh;omega
  exact (high _ ht (hh.imp_right Or.inr)).trans (fv _ ht hh')

def head (step : ℕ) : Code :=
  Raw.next (.copy 40 35) <|
  Raw.next (.copy 37 36) <|
  Raw.next (.const 38 step) <|
  .atom (.const 39 1)

theorem head_run (I : Store) (r : ℕ) (hs : s ≤ w) {step : ℕ}
    (h₁ : m 35 = b) (h₂ : m 36 = N) (hb : 45 ≤ b) (hb' : b ≤ s)
    (hN : N ≤ w) (hstep : step ≤ w) :
    ∃ out, Run I r s w (head step) m out 67 ∧ out 40 = b ∧ out 37 = N ∧
      out 38 = step ∧ out 39 = 1 ∧ ∀ t, t < 37 ∨ 41 ≤ t → out t = m t := by
  let a := set m 40 b
  let v := set a 37 N
  let z := set v 38 step
  let u := set z 39 1
  have r₁ : Run I r s w (.atom (.copy 40 35)) m a 16 :=
    atom_value (i := .copy 40 35) (z := ↑b) (by simp [Instr.access];omega)
      h₁ (by rw [Int.natAbs_natCast];omega)
  have r₂ : Run I r s w (.atom (.copy 37 36)) a v 16 :=
    atom_value (i := .copy 37 36) (z := ↑N) (by simp [Instr.access];omega)
      ((set_ne _ _ (by decide)).trans h₂) (by rw [Int.natAbs_natCast];omega)
  have r₃ : Run I r s w (.atom (.const 38 step)) v z 16 :=
    atom_value (i := .const 38 step) (z := ↑step) (by simp [Instr.access];omega)
      rfl (by rw [Int.natAbs_natCast];omega)
  have r₄ : Run I r s w (.atom (.const 39 1)) z u 16 :=
    atom_value (i := .const 39 1) (z := 1) (by simp [Instr.access];omega) rfl (by simp;omega)
  refine ⟨u,.seq r₁ (.seq r₂ (.seq r₃ r₄)),?_,?_,?_,set_same _ _ _,?_⟩
  · simp [u,z,v,a,Ram.set]
  · simp [u,z,v,Ram.set]
  · simp [u,z,Ram.set]
  intro t ht
  exact (set_ne _ _ (by omega)).trans ((set_ne _ _ (by omega)).trans
    ((set_ne _ _ (by omega)).trans (set_ne _ _ (by omega))))

end Word3.Rank.BinData
