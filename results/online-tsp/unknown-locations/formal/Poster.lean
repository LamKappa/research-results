import TraceTime
namespace UnknownLocations.Cost
open OnlineRTSP.Stack OnlineRTSP.Bit

def recordData (u : UnknownLocations.Visit) := (u.job,u.stamp)
instance recordCodec : Codec UnknownLocations.Visit := ⟨fun u => encode (recordData u)⟩

abbrev Cursor := Job × Rat × List UnknownLocations.Visit

def shift (c : Cursor) (x : Job) : Cursor :=
  let t := c.2.1+dist c.1 x
  (x,t,c.2.2++[⟨x,t⟩])

theorem readback (l : List Job) (c : Cursor) :
    (l.foldl shift c).2.2 = c.2.2 ++ drive c.1 c.2.1 l := by
  induction l generalizing c with
  | nil => simp [drive]
  | cons a l ih =>
    rw [List.foldl_cons,ih,drive]
    simp [shift]

theorem drive_limits (l : List Job) (c : Cursor) :
    let result := l.foldl shift c
    width result.1 ≤ width c.1+width l ∧
    rwid result.2.1 ≤ rwid c.2.1+width c.1+2*width l ∧
    ∀ u ∈ drive c.1 c.2.1 l, width u.job ≤ width l ∧
      rwid u.stamp ≤ rwid c.2.1+width c.1+2*width l := by
  induction l generalizing c with
  | nil => simp [drive,width_nil]; omega
  | cons a l ih =>
    have d : rwid (shift c a).2.1 ≤ rwid c.2.1 + width c.1 + width a + 2 := by
      apply Nat.le_trans (OnlineRTSP.width_add ..)
      have := cost_dist c.1 a; unfold rwid;omega
    obtain ⟨p,q,r⟩ := ih (shift c a)
    have z : (shift c a).1 = a := rfl
    rw [List.foldl_cons,drive]
    simp only [width_cons]
    rw [z] at p q
    refine ⟨by omega,by omega,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with e|e
    · subst u
      change width a ≤ _ ∧ rwid (shift c a).2.1 ≤ _
      omega
    · obtain ⟨h1,h2⟩ := r u e
      rw [z] at h2
      omega

theorem drive_length (l : List Job) (j : Job) (t : Rat) :
    (drive j t l).length = l.length := by
  induction l generalizing j t <;> simp_all [drive]

def limit (t : Rat) (m : Nat) := rwid t + width depot + 2*m
def cursorLimit (t : Rat) (m : Nat) :=
  width depot + m + (8*limit t m+7 + ((m+(8*limit t m+7)+1+1)*m+1) + 1) + 1

theorem shift_bound (l : List Job) (t : Rat) (m : Nat) (le : width l ≤ m) :
    width (l.foldl shift (depot,t,[])) ≤ cursorLimit t m := by
  obtain ⟨x,h,z⟩ := drive_limits l (depot,t,[])
  let u : Cursor := l.foldl shift (depot,t,[])
  have b : width u.1 ≤ width depot + m := Nat.le_trans x (Nat.add_le_add_left le _)
  have q : rwid u.2.1 ≤ limit t m := Nat.le_trans h (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)
  have v : width u.2.1 ≤ 8*limit t m+7 :=
    Nat.le_trans (rwidth _).2 (Nat.add_le_add_right (Nat.mul_le_mul_left _ q) _)
  have r : ∀ a ∈ drive depot t l, width a ≤ m+(8*limit t m+7)+1 := by
    intro a ha
    obtain ⟨j,k⟩ := z a ha
    have cap : rwid a.stamp ≤ limit t m :=
      Nat.le_trans k (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)
    have hh := (rwidth a.stamp).2
    change width (a.job,a.stamp) ≤ _
    rw [width_pair];unfold rwid at cap;omega
  have rv : u.2.2 = drive depot t l := by simp only [u,readback,List.nil_append]
  have ln : (drive depot t l).length ≤ m := by rw [drive_length]; have := width_length l;omega
  have size := Nat.le_trans (width_list r) (Nat.add_le_add_right (Nat.mul_le_mul_left _ ln) 1)
  change width (u.1,u.2.1,u.2.2) ≤ _
  rw [width_pair,width_pair,rv];unfold cursorLimit;omega

variable {I : Type} {n : I → Nat} {s : I → Expr} {l : I → List Job} {t : I → Rat}

theorem drive_time (a : Ready n s t) (h : Ready n s l) :
    Ready n s (fun i => drive depot (t i) (l i)) := by
  have start := (h.const depot).pair (a.pair (h.nil UnknownLocations.Visit))
  have stepB := ((a.ratBound.plus (Bounded.const _ (width depot))).plus
    ((Bounded.const _ 2).times h.bound))
  have q := ((Bounded.const _ 8).times stepB).plus (Bounded.const _ 7)
  have u := (((h.bound.plus q).plus (Bounded.const _ 1)).plus (Bounded.const _ 1))
  have y := (u.times h.bound).plus (Bounded.const _ 1)
  have cap := (((Bounded.const _ (width depot)).plus h.bound).plus
    ((q.plus y).plus (Bounded.const _ 1))).plus (Bounded.const _ 1)
  have short : SmallSteps n l (fun i => (depot,t i,[])) (fun _ => shift) := by
    apply (cap.reindex AtStep.i).le
    intro j; exact shift_bound _ _ _ j.prev_le
  have out : Ready n s (fun i => (l i).foldl shift (depot,t i,[])) := by
    apply h.foldWith start short
    intro z x state _
    have r := state.snd.fst.ratAdd (distance state.fst x)
    have w : Ready (fun j => n j.i) z
        (fun j => UnknownLocations.Visit.mk j.a (j.acc (fun i => (depot,t i,[]))
          (fun _ => shift) |>.2.1 + dist (j.acc (fun i => (depot,t i,[])) (fun _ => shift)).1 j.a)) :=
      x.pair r
    exact x.pair (r.pair (state.snd.snd.append (w.cons (x.nil _))))
  exact out.snd.snd.same (fun i => by simp only [readback,List.nil_append])

instance tripFaith : Faithful Trip where
  inj := by
    intro x y h
    have a : tripData x = tripData y := Faithful.inj h
    cases x; cases y; simp_all [tripData]
instance visitFaith : Faithful UnknownLocations.Visit where
  inj := by
    intro x y h
    have a : recordData x = recordData y := Faithful.inj h
    cases x; cases y; simp_all [recordData]

abbrev Panel := Trip × List UnknownLocations.Visit × Rat
def post (f : Trip) : Panel := (f,f.records,f.finish)
def script (L : List Trip) := L.map post

theorem posting {L : I → List Trip} (h : Ready n s L) :
    Ready n s (fun i => script (L i)) := by
  apply h.mapWith
  intro z a _
  have v : Ready (fun j => n j.i) z (fun j => tripData j.a) := a
  have fin := v.fst.ratAdd (walk_time (v.const depot) v.snd)
  exact a.pair ((drive_time v.fst v.snd).pair fin)

theorem script_eq (l : List Trip) :
    (script l).map Prod.fst = l ∧
    (script l).flatMap (fun e => e.2.1) = records l := by
  induction l with
  | nil => exact ⟨rfl,rfl⟩
  | cons f fs ih =>
    change ((post f :: script fs).map Prod.fst = _) ∧ _
    unfold script records at *
    simp only [List.map_cons,List.flatMap_cons,post,ih.1,ih.2,and_self]

-- Static hypothesis for the general reduction, expressed only on isolated
-- matrix inputs. The actual solver satisfies it by a uniform PT program.
abbrev MatIndex := {b : List Job // SiteMetric b}
def StaticProgram (f : Solver) :=
  Ready (fun j : MatIndex => width (matrix j.val)) (fun j => encode (matrix j.val))
    (fun j => f (matrix j.val))

theorem generic {f : Solver} (h : StaticProgram f) : Efficient f := by
  intro J N z r read good
  let tag : J → MatIndex := fun i => ⟨r i,good i⟩
  exact PT.seq read ((PT.reindex h tag).scale read.bound)

theorem baseline_program : StaticProgram Static.solve :=
  matrix_time (I:=MatIndex) (r:=Subtype.val) (Ready.id (Bounded.base _)) Subtype.property

variable {ρ : Rat} {f : Solver}
def reply (ρ : Rat) (f : Solver) (a : List Job) :=
  (a,script (strategy ρ f a).log)
def bytes {X : Type} [Codec X] (x : X) := pack (encode x)

theorem unique {X : Type} [Codec X] [Faithful X] {x y : X}
    (e : bytes x = bytes y) : x = y := Faithful.inj (encoding_inj e)

abbrev Input := {v : List Job × Job // Calendar (v.1 ++ [v.2])}

theorem one_update (p : 1 ≤ ρ) (ok : Plain ρ f) (pt : StaticProgram f) :
    ∃ (vm : OnlineRTSP.Machine) (q : OnlineRTSP.Poly),
      ∀ (a : List Job) (x : Job), Calendar (a ++ [x]) →
      ∃ k, vm.Sends (bytes (a,x)) k (bytes (reply ρ f (a ++ [x]))) ∧
        k ≤ q.atN (width (a,x)) := by
  have inp : Ready (fun i : Input => width i.val) (fun i => encode i.val) Subtype.val :=
    Ready.id (Bounded.base _)
  have rows := inp.fst.append (inp.snd.cons (inp.nil Job))
  have evaluated := run_time p ok (generic pt) rows (fun i => i.property)
  have packet := rows.pair (posting (dataReady evaluated).fst)
  obtain ⟨vm,q,go⟩ := output packet
  exact ⟨vm,q,fun a x c => go ⟨(a,x),c⟩⟩

#print axioms one_update
#print axioms baseline_program
end UnknownLocations.Cost
