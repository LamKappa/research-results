import RP.Tempo.Delivery

namespace Tempo.Matrix
open QCode Tickets Finset
namespace Input

def extent (a : Input) := a.n+a.d
def basis (a : Input) := 4 + 2*(a.n+4)
def area (a : Input) := a.n * a.basis
def spanCost (a : Input) := 4+2*(a.d+4)+a.area
def initialBudget (a : Input) := 4+2*a.area+a.d*(4+2*a.spanCost)

theorem fin_bound {n : ℕ} (m : Scale) (v : Fin n) :
    room m v ≤ n+4 := by
  change m.size [(v.val:ℚ)] ≤ _
  rw [Scale.more,Scale.empty,Nat.add_zero]
  exact (m.header _).trans (Nat.add_le_add_right v.isLt.le _)

theorem row_size (a : Input) (m : Scale) (S : Finset (Fin a.n)) :
    room m S ≤ a.area := by
  have hlen : S.serial.length ≤ a.n := by
    rw [length_serial]
    simpa only [Fintype.card_fin] using card_le_univ S
  exact (room.total m (l:=S.serial) (x:=a.n+4) fun _ _ => fin_bound ..).trans
    (Nat.mul_le_mul_right _ hlen)

theorem substance (a : Input) (m : Scale) : m.size a.supply ≤ a.initialBudget := by
  have hl : (columns a.rows a.entry).serial.length ≤ a.d := by
    rw [length_serial]
    exact card_image_le.trans (by simp)
  have hcol : room m (columns a.rows a.entry) ≤ a.d * (4+2*a.spanCost) := by
    refine (room.total m (l:=(columns a.rows a.entry).serial)
      (x:=a.spanCost) ?_).trans (Nat.mul_le_mul_right _ hl)
    intro z _
    exact (room.pair_le m z.1 z.2).trans
      (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (fin_bound ..)) _)
        (row_size a m _))
  exact (room.pair_le m a.rows (columns a.rows a.entry)).trans
    (Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ (a.row_size m a.rows)) _) hcol)

theorem initial_small : Small extent initialBudget := by
  have hr := (Small.refl extent).mono (g:=Input.n) fun _ => Nat.le_add_right ..
  have hc := (Small.refl extent).mono (g:=Input.d) fun _ => Nat.le_add_left ..
  have e := Small.const extent 4
  have t := Small.const extent 2
  have ha := hr.mul (e.add (t.mul (hr.add e)))
  have hb := (e.add (t.mul (hc.add e))).add ha
  exact (e.add (t.mul ha)).add (hc.mul (e.add (t.mul hb)))

theorem time (m : Scale) (k d : ℕ) :
    ∃ p : Program, ∃ e : ℕ, ∀ a : Input,
      (p.run m a.supply).1 = word (result k d a) ∧
      (p.run m a.supply).2 ≤ (a.n+a.d+2)^e := by
  obtain ⟨p,hp,hq⟩ := (display m Input.rows Input.entry k d).use
  obtain ⟨e,he⟩ := (initial_small.mono (g:=fun a => m.size a.supply)
    fun a => a.substance m).trans hq
  exact ⟨p,e,fun a => ⟨hp a,he a⟩⟩

/-- A single program (for the chosen tariff) and a single power cover
the entire input family. The exact same explicit pages are time-bounded
and satisfy the per-row and all-subset contract. -/
theorem uniform (m : Scale) (k d : ℕ) (hd : 0<d) :
    ∃ p : Program, ∃ e : ℕ, ∀ a : Input, a.Promised k →
       let run := p.run m a.supply
       run.2 ≤ (a.n+a.d+2)^e ∧
       ∃ L : List (Page (Fin a.n) (Fin a.d)),run.1=word L ∧
         L=result k d a ∧ a.Valid k d L := by
  obtain ⟨p,e,h⟩ := time m k d
  exact ⟨p,e,fun a hk => ⟨(h a).2,_,(h a).1,rfl,a.valid hk hd⟩⟩

end Input
end Tempo.Matrix
