import BOne.FindResult

/- Adapted from Word3/ResolveTurn.lean in W1 for the B1 integer design. -/

/-! The projection, marks and corrected columns of an actual Main.Turn
feed a single physical witness computation. The final reader uses the
same archive pointer, independently of the length of the input lists. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 550000
namespace BOne.Resolve.Turn
open Word3 Word3.Resolve
open Ram
variable {κ p m k w N K : ℕ} [Fact p.Prime] {T : BOne.Setup.Rig κ p m k}
  {D : Device} {r y : Store}

def view (j : Main.Turn T w N K) : View T w := ⟨j.x,j.q,Main.ptr j.x 7⟩
def work (j : Main.Turn T w N K) := Main.ptr j.x 8
def bank (j : Main.Turn T w N K) := Main.ptr j.x 9

variable {j : Main.Turn T w N K}

def Loaded (j : Main.Turn T w N K) (D : Device) (s : Store) :=
  Main.Enter j D s ∧ Main.Fixed j.x j.q (Relocate.view (Setup.ranks j.x) s) ∧
    Bins.Decoded T j.x.inst j.x.n j.q (Main.ptr j.x 7) s

theorem Loaded.stable (h : Loaded j D r) (e : Keep r y 20 (Setup.front j.x)) :
    Loaded j D y := by
  have same : Relocate.view (Setup.ranks j.x) y = Relocate.view (Setup.ranks j.x) r :=
    funext fun i => e _ (.inr ((Main.front j.x).trans (Nat.le_add_right ..)))
  have lo := (Main.front j.x).trans (Main.above j.x 7)
  exact ⟨h.1.stable e,by rw [same];exact h.2.1,decoded_move h.2.2
    (fun i hi _ => e i (.inr (lo.trans hi)))⟩

def loaded (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) : Context (Main.Turn T w N K) where
  n j := j.x.n
  first := 20
  fence j := Setup.front j.x
  ready := Loaded
  stable := Loaded.stable

private theorem deployed_form :
    (View.deployed (T:=T) (w:=w)) =
      fun v : View T w => v.castPlan v.plan := rfl

private theorem cast_form (v : View T w) : v.castPlan =
    fun a : Rank.Plan p (v.d+1) v.h v.low => a := rfl

private theorem plan_form :
    (View.plan (T:=T) (w:=w)) =
      fun v : View T w => Rank.selectedPlan p v.inst v.b v.off Size.order v.h v.l v.t
        (Size.empty p v.d) v.q := rfl

private theorem final_form :
    (Physical.Task.final (p:=p) (m:=m) (k:=Size.order) (B:=Size.fixedBase κ)
      (κ:=κ) (g:=w) (q:=Size.invSlack)) =
    fun x : Physical.Task p m Size.order (Size.fixedBase κ) κ w Size.invSlack =>
      Rank.selectedPlan p x.x (Size.fixedBase κ) (x.n^κ) Size.order x.job.h x.job.l x.job.t
      (Size.empty p x.d) x.c := rfl

theorem deployed_eq (j : Main.Turn T w N K) :
    (view j).deployed = Main.selected j.x j.q := by
  have h1 := congrFun deployed_form (view j)
  have h2 := congrFun (cast_form (view j)) (view j).plan
  have h3 := congrFun plan_form (view j)
  have h4 := congrFun final_form (j.x.turn j.q)
  have h5 := congrFun (Main.expanded j.x) j.q
  exact (h1.trans (h2.trans h3)).trans (h4.symm.trans h5.symm)

theorem Loaded.available (h : Loaded j D r) : (view j).available r := by
  unfold View.available
  rw [deployed_eq]
  exact ⟨h.2.1.state.labels,h.2.1.marked,h.2.2⟩

theorem bounds (u : BOne.Setup.Data T w) :
    stop (Main.ptr u 8) u.n ≤ Main.ptr u 9 ∧ need u (Main.ptr u 9) ≤ Main.volume u := by
  have sep : Main.ptr u 8+u.z^(Dims.reserve+1+1+1) ≤ Main.ptr u 9 :=
    (Nat.add_le_add_left (Main.stretch u (j:=(Dims.reserve+1+1+1)) (by decide)) _).trans
      (Main.next_ptr u (by decide : 8 < 9))
  have h := placed u _ _ sep
  exact ⟨h.1,h.2.trans ((Nat.add_le_add_left
    (Main.stretch u (j:=(Dims.reserve+1+1)) (by decide)) _).trans (Main.next_ptr u (by decide : 9 < 10)))⟩

theorem Loaded.mounted (h : Loaded j D r) : Mounted (view j) (work j) (bank j) D r := by
  have lo : Main.unit j.x ≤ Main.ptr j.x 8 :=
    (Nat.le_add_left ..).trans (Main.next_ptr j.x (by decide : 0 < 8))
  have hi : Main.ptr j.x 7+2*Main.width j.x ≤ Main.ptr j.x 8 :=
    (Nat.add_le_add_left (Main.map_end j.x j.1.cols).2.2 _).trans
      (Main.next_ptr j.x (by decide : 7 < 8))
  exact ⟨h.1.live.1,h.1.live.2,h.1.carry,h.available,j.1.core.trans lo,
    (Main.front j.x).trans (Main.above j.x 7),hi,((bounds j.x).2.trans h.1.room)⟩

theorem driver (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :
    Driver (view (T:=T) (w:=w) (N:=N) (K:=K)) work bank := by
  have e := mounted_source (V:=view (T:=T) (w:=w) (N:=N) (K:=K)) (W:=work) (R:=bank)
  refine ⟨e.nat (Main.ptr_read T w 7),e.nat (Main.ptr_read T w 8),e.nat (Main.ptr_read T w 9),?_,?_⟩
  · exact fun j => (Main.front j.x).trans (Main.above j.x 8)
  exact fun j => (bounds j.x).1

theorem inlet (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :
    Embeds (loaded T w N K) (mounted view work bank) id :=
  ⟨fun _ => rfl,le_rfl,fun _ => rfl,fun h => h.mounted⟩

private theorem enlarge {z i b : ℕ} (h : 0 < z) (e : i ≤ b) : z^i ≤ z^b :=
  Nat.pow_le_pow_right h e

theorem within (u : BOne.Setup.Data T w) : allowance u ≤ Main.cost u :=
  (elapsed_small u).trans (enlarge u.positive (by decide : (elapsedBits+1) ≤ Main.tick))

theorem advance (h : Saved (view j) (bank j) r y)
    (before : Suffix j.x (bank j) (Columns.carryWord j.q+1) r) :
    Suffix j.x (bank j) (Columns.carryWord j.q) y := by
  intro i hi
  rcases eq_or_lt_of_le hi with eq|lt
  · have e : (view j).ordinal = i := Fin.ext eq
    exact Eq.mp (congrArg (archive j.x (bank j) y) e) h.current
  exact h.extend (before i lt)

structure Returned (j : Main.Turn T w N K) (D : Device) (r y : Store) : Prop where
  enter : Main.Enter j D y
  control : y 17 = r 17 ∧ y 18 = r 18 ∧ y 19 = r 19
  kept : ∀ i, Setup.front j.x ≤ i → i < Setup.tail j.x → y i = r i
  step : Suffix j.x (Main.ptr j.x 9) (Columns.carryWord j.q + 1) r →
    Suffix j.x (Main.ptr j.x 9) (Columns.carryWord j.q) y
  saved : Saved (view j) (bank j) r y

theorem returned (h : Loaded j D r)
    (g : Committed (mounted view work bank) view work bank j D r y) :
    Returned j D r y := by
  have d := driver T w N K
  have same := d.controls g
  have e : Main.Enter j D y :=
    ⟨⟨g.1.ports,g.1.common⟩,h.1.room,same.2.1.trans h.1.carry,same.2.2.trans h.1.one⟩
  exact ⟨e,same,d.banks g,advance g.2.2,g.2.2⟩

theorem within_final (u : BOne.Setup.Data T w) : finalTicks u ≤ Main.cost u :=
  (finish_small u).trans (enlarge u.positive (by decide : (Dims.reserve+1+1) ≤ Main.tick))

attribute [local irreducible] Main.cost allowance

theorem resolve (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :
    Does (loaded T w N K) (fun j => allowance j.x) Returned := by
  have body := (driver T w N K).body.extend (inlet T w N K)
  apply body.imp
  intro j D r y h done
  exact returned (j:=j) h done

theorem run (T : BOne.Setup.Rig κ p m k) (w N K : ℕ) :
    Does (loaded T w N K) (fun j => Main.cost j.x) Returned :=
  (resolve T w N K).widen (fun j => within j.x)

theorem terminal_ready {u : BOne.Setup.Data T w} (ports : Setup.Ports u D y)
    (room : Main.volume u ≤ D.words) (his : Suffix u (Main.ptr u 9) 0 y) :
    (terminal (fun x : BOne.Setup.Data T w => Main.ptr x 9)).ready u D y :=
  ⟨ports,(Main.front u).trans (Main.above u 9),(bounds u).2.trans room,his.finish⟩

theorem last (h : Main.Enter j D y) (his : Suffix j.x (Main.ptr j.x 9) 0 y) :
    (terminal (fun u : BOne.Setup.Data T w => Main.ptr u 9)).ready j.x D y :=
  terminal_ready h.live.1 h.room his

theorem final (T : BOne.Setup.Rig κ p m k) (w : ℕ) :
    Does (terminal (fun u : BOne.Setup.Data T w => Main.ptr u 9)) Main.cost
      (fun u _ _ y => u.inst.Answers y) :=
  (finish (Main.ptr_read T w 9)).widen within_final

end BOne.Resolve.Turn
