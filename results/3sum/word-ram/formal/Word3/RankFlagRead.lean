import Word3.RankFlag

namespace Word3.Rank.Deploy.Job
open Word3.Ram DotRam Packed
variable {p k r s w i j base dst src x : ℕ} [hp : Fact p.Prime]
variable {J : Job p k} {P : J.Final} {m : Store}

def labelWord (src dst : ℕ) : Code :=
  Raw.next (.bin dst .add src 2) (.atom (.load dst dst))

theorem labelWord_run (I : Store) (r : ℕ) (hs : s ≤ w)
    (hd : 3 ≤ dst) (hd' : dst ≤ 5) (hs₁ : 22 ≤ src) (hs₂ : src < s)
    (hb : 22 ≤ base) (he : base+i < s)
    (hm : m src = base) (hi : m 2 = i) (hx : m (base+i) = x) (hw : x ≤ w) :
    ∃ out, Run I r s w (labelWord src dst) m out 33 ∧ out dst = x ∧
      ∀ j, j ≠ dst → out j = m j := by
  let u := set m dst (↑(base+i) : ℤ)
  have ru : Run I r s w (.atom (.bin dst .add src 2)) m u 16 :=
    atom_value (i := .bin dst .add src 2) (z := ↑(base+i))
      (by simp [Instr.access];omega) (by simp [Instr.value,hm,hi,Op.eval]) (read_nat (by omega))
  have rr : Run I r s w (.atom (.load dst dst)) u (set u dst x) 16 :=
    atom_value (i := .load dst dst) (z := x)
      (by simp [Instr.access,u];omega)
      (by rw [Instr.value,show u dst = ↑(base+i) from set_same _ _ _,Int.toNat_natCast]
          exact (set_ne _ _ (by omega)).trans hx) (read_nat hw)
  exact ⟨_,.seq ru rr,set_same _ _ _,fun _ hj =>
    (set_ne _ _ hj).trans (set_ne _ _ hj)⟩

def labelTriple (k : ℕ) : Code :=
  .seq (labelWord (header k+28) 3) <|
  .seq (labelWord (header k+29) 4) (labelWord (header k+30) 5)

theorem powers (J : Job p k) :
    p^J.h ≤ J.power ∧ p^J.l ≤ J.power ∧ p^J.t ≤ J.power ∧ p^(J.h+J.l) ≤ J.power := by
  unfold power
  refine ⟨?_,?_,?_,?_⟩ <;> exact Nat.pow_le_pow_right hp.out.pos (by omega)

theorem triple_run (I : Store) (r : ℕ) (reg : J.Regions s w) (power : J.power ≤ w)
    (state : J.State J.l J.t P m) {i : Fin J.total} (hm : m 2 = i.val) :
    ∃ out, Run I r s w (labelTriple k) m out 101 ∧
      out 3 = J.HCode P i ∧ out 4 = J.DCode J.l J.t P i ∧ out 5 = J.TCode J.l J.t P i ∧
      ∀ j, j < 3 ∨ 5 < j → out j = m j := by
  have ord := reg.order
  have := reg.full
  have saved := state.fixed.saved
  have width := J.powers
  have hw : J.HCode P i ≤ w := (pack_lt _).le.trans (width.1.trans power)
  have dw : J.DCode J.l J.t P i ≤ w := (pack_lt _).le.trans (width.2.1.trans power)
  have tw : J.TCode J.l J.t P i ≤ w := (pack_lt _).le.trans (width.2.2.1.trans power)
  obtain ⟨u,ru,hx,fu⟩ := labelWord_run (dst := 3) I r reg.short (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega) saved.high hm (state.labels.high i) hw
  obtain ⟨v,rv,hy,fv⟩ := labelWord_run (dst := 4) I r reg.short (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    ((fu _ (by omega)).trans saved.middle) ((fu _ (by decide)).trans hm)
    ((fu _ (by omega)).trans (state.labels.middle i)) dw
  have stay (j) (h : j < 3 ∨ 4 < j) : v j = m j :=
    (fv j (by omega)).trans (fu j (by omega))
  obtain ⟨out,ro,hz,fo⟩ := labelWord_run (dst := 5) I r reg.short (by decide) (by decide)
    (by omega) (by omega) (by omega) (by omega)
    ((stay _ (by omega)).trans saved.tail) ((stay _ (by decide)).trans hm)
    ((stay _ (by omega)).trans (state.labels.tail i)) tw
  exact ⟨_,.seq ru (.seq rv ro),(fo _ (by decide)).trans ((fv _ (by decide)).trans hx),
    (fo _ (by decide)).trans hy,hz,fun _ hj =>
      (fo _ (by omega)).trans (stay _ (by omega))⟩

end Word3.Rank.Deploy.Job
