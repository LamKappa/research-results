import Candidate.Contacts
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}

variable {x y o : V}

def stepFee (d : Space V) (se : List (Ball V)) (s t : Stage V) (o x y : V) (b : Ball V) :=
  d.d (retract d se s t o b x) (retract d se s t o b y)

theorem Pairing.radial (h : Pairing d pool se s t o) (m : x ∈ pool)
    (outside : sameCell d se t x y=false) :
    sumOn (labelList se t) (fun a =>
      d.d (retract d se s t o a x) (Geo.center d se t o a)) ≤ charge d pool se t x y := by
  rw [charge,outside,ite_eq_right (by decide)]
  cases b : Geo.house d se t x with
  | none =>
    have eq : (fun a => d.d (retract d se s t o a x) (Geo.center d se t o a)) =
        fun _ : Ball V => (0:Rat) := by funext i;simp [retract,b,d.diag]
    rw [eq,all_zero];exact Rat.le_refl
  | some a =>
    let f := fun u => d.d (project d se s o x) (Geo.center d se t o u)
    have eq : (fun i => d.d (retract d se s t o i x) (Geo.center d se t o i)) =
        fun i => if a=i then f i else 0 := by
      funext i;simp only [retract,b,Option.some.injEq,f];split <;> simp [d.diag]
    have mem := h.coarse.ok.label b
    rw [eq,isolate mem (h.data.simple.filter _)]
    exact diameter_bound d (contact_iff.mp (h.image (cell_iff.mpr ⟨m,b⟩))).1
      (contact_iff.mp (h.center mem)).1

theorem Pairing.outer (h : Pairing d pool se s t o) (m : x ∈ pool) (w : y ∈ pool)
    (outside : sameCell d se t x y=false) :
    sumOn (labelList se t) (stepFee d se s t o x y) ≤
      charge d pool se t x y+charge d pool se t y x := by
  have h1 := h.radial m outside
  have h2 := h.radial w ((same_exchange (x:=y)).trans outside)
  apply Rat.le_trans _ (Rat.le_trans ((Rat.add_le_add_right).mpr h1) ((Rat.add_le_add_left).mpr h2))
  rw [←sumOn_add]
  apply sumOn_mono
  intro i _
  rw [d.symm (retract d se s t o i y)]
  exact d.tri .. 

theorem Pairing.inner (h : Pairing d pool se s t o) (same : sameCell d se t x y=true) :
    sumOn (labelList se t) (stepFee d se s t o x y) =
      d.d (project d se s o x) (project d se s o y) := by
  obtain ⟨a,j,k⟩ := together.mp same
  let f := fun _ : Ball V => d.d (project d se s o x) (project d se s o y)
  have eq : stepFee d se s t o x y = fun b => if a=b then f b else 0 := by
    funext b;simp only [stepFee,retract,j,k,Option.some.injEq,f];split <;> simp [d.diag]
  rw [eq,isolate (h.coarse.ok.label j) (h.data.simple.filter _)]

theorem Pairing.step (h : Pairing d pool se s t o) (m : x ∈ pool) (w : y ∈ pool) :
    sumOn (labelList se t) (stepFee d se s t o x y) ≤
      (if joint d se t x y then d.d x y else 0) - (if joint d se s x y then d.d x y else 0) +
      (charge d pool se s x y + charge d pool se s y x) +
      (charge d pool se t x y + charge d pool se t y x) := by
  rw [h.coarse.separate.joint]
  cases u : sameCell d se t x y with
  | true =>
    rw [h.inner u,ite_eq_left rfl]
    have p := h.fine.payment h.data h.root m w
    have := charge_nonneg d pool se t x y;have := charge_nonneg d pool se t y x
    grind
  | false =>
    have z : sameCell d se s x y=false :=
      Bool.eq_false_iff.mpr (fun k => by have := h.after.internal h.data h.coarse.separate k;grind)
    rw [h.fine.separate.joint,z,ite_eq_right (by decide)]
    have p := h.outer m w u
    have := charge_nonneg d pool se s x y;have := charge_nonneg d pool se s y x
    grind

theorem Pairing.charges {g : Graph V} (h : Pairing d pool se s t o) (loc : Local pool g) :
    sumOn (labelList se t) (fun b => sumOn g (fun p => stepFee d se s t o p.1 p.2 b)) ≤
      fee d pool se g (s,t) := by
  rw [commute (labelList se t) g (fun b p => stepFee d se s t o p.1 p.2 b)]
  simp only [fee,Geo.charges,interior]
  rw [←minus_total,←sumOn_add,←sumOn_add]
  exact sumOn_mono _ (fun e m => h.step (loc e m).1 (loc e m).2)

end OnlineRTSP.Geo
