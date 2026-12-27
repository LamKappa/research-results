import Candidate.Offline2087.Sheets
namespace Offline2087.Blocks
open OnlineRTSP OnlineRTSP.Network Quota Island Rent

variable {C V : Type} [DecidableEq V] [DecidableEq C]
    {f : Field C V} {g h b : Routes C V} {S T : Side V} {p q : Post C V}
    {i j : C} {x y : V} {e : C × Edge V} {u : Edge V} {r : C × V}
    {K Q : Nat} {A B : Rat}

variable {l : List (Patch C V)} {a : Patch C V}

theorem Assembly.relay (w : Assembly f S p g b l)
    (const : ConstantOn T (paint (now b l) i)) :
    ∃ U : V → Bool, ConstantOn U (paint g i) ∧
      ∀ x∈offered (pins p) (paint b) i, U x=T x := by
  classical
  let M := offered (pins p) (paint b) i
  let tag := fun x => ∃ a ∈ l, a.area x=true ∧
    ∃ y ∈ pins a.pins i, Linked (paint a.old i) x y ∧ T y=true
  let U := fun x => decide (tag x)
  have on (v) (m : v ∈ M) : S v=true := by
    rcases List.mem_append.mp m with t|t
    · exact w.legal.mark t
    obtain ⟨e,k,rfl|rfl⟩ := (vertex_iff ..).mp t
    · exact (w.legal.onroute ((w.source i e).mpr (.inl k))).1
    · exact (w.legal.onroute ((w.source i e).mpr (.inl k))).2
  have agree (x) (m : x∈M) : U x=T x := by
    apply Bool.eq_iff_iff.mpr
    rw [show U x=decide (tag x) from rfl,decide_eq_true_eq]
    constructor
    · rintro ⟨a,v,h,y,t,k,q⟩
      have xx := (w.seam _ v _ _).mpr ⟨h,m⟩
      have z := (w.obtained _ v).links i x xx y t k
      exact (z T (fun e u => const e (now_iff.mpr (.inr ⟨a,v,u⟩)))).trans q
    · intro t
      obtain ⟨a,v,h⟩ := (w.cover x).mp (on _ m)
      exact ⟨a,v,h,x,(w.seam _ v _ _).mpr ⟨h,m⟩,Linked.refl _ _,t⟩
  have forward (a) (m : a∈l) (x y) (u : a.area x=true) (v : a.area y=true)
      (k : Linked (paint a.old i) x y) (t : U x=true) : U y=true := by
    obtain ⟨d,b,w₀,z,n,l₀,j⟩ := (show tag x from of_decide_eq_true t)
    have e := w.same _ m _ b _ u w₀
    subst d
    exact decide_eq_true ⟨a,m,v,z,n,k.symm.trans l₀,j⟩
  refine ⟨U,?_,agree⟩
  intro e m
  rcases (w.source i e).mp m with d|⟨a,u,k⟩
  · rw [agree _ (List.mem_append_right _ (endpoints _ _ d).1),
      agree _ (List.mem_append_right _ (endpoints _ _ d).2)]
    exact const e (now_iff.mpr (.inl d))
  · have q := (w.proper _ u).onroute k
    exact Bool.eq_iff_iff.mpr
      ⟨forward _ u _ _ q.1 q.2 (joined k),forward _ u _ _ q.2 q.1 (joined k).symm⟩

theorem Assembly.connected (w : Assembly f S p g b l) (i : C) :
    attached (pins p i) (paint (now b l) i) := by
  intro T t c
  obtain ⟨U,k,z⟩ := w.relay c
  have all := w.legal.connected i U (fun x m =>
    (z x (List.mem_append_left _ m)).trans (t x m)) k
  have on (x) (m : x∈offered (pins p) (paint b) i) : T x=true := by
    rw [←z _ m]
    rcases List.mem_append.mp m with a|a
    · exact (z _ (List.mem_append_left _ a)).trans (t _ a)
    obtain ⟨e,v,r⟩ := (vertex_iff ..).mp a
    obtain ⟨l,u⟩ := all e ((w.source i e).mpr (.inl v))
    rcases r with rfl|rfl <;> assumption
  intro e m
  rcases now_iff.mp m with a|⟨r,u,v⟩
  · exact ⟨on _ (List.mem_append_right _ (endpoints _ _ a).1),
      on _ (List.mem_append_right _ (endpoints _ _ a).2)⟩
  · exact (w.obtained r u).valid.connected i T (fun x m => on _ ((w.seam r u i x).mp m).2)
      (fun e k => c e (now_iff.mpr (.inr ⟨r,u,k⟩))) e v

theorem Assembly.valid (w : Assembly f S p g b l) : Fits f S p g (now b l) := by
  refine ⟨⟨w.legal.posts,fun _ m => w.roads m,w.served,w.connected,?_⟩,w.parity,?_⟩
  · intro i x m
    rw [w.parity] at m;exact w.legal.odd _ _ m
  · intro i x v y h t X c
    obtain ⟨U,k,z⟩ := w.relay c
    rw [←z x (List.mem_append_left _ v),←z y (List.mem_append_left _ h)]
    exact t U k
end Offline2087.Blocks
