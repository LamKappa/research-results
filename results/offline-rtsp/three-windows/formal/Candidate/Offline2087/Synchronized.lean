import Candidate.Offline2087.Chain
namespace Offline2087.Growth
open OnlineRTSP OnlineRTSP.Network Payment Quota
variable {V : Type} {s t : State V} {i : Instance V} {m n : Move V}

structure Sync (vs : List V) (s t : State V) : Prop where
  load : ∀ e, Quota.load s.dual e = Quota.load t.dual e
  debt : ∀ C, Quota.debt vs s.dual C = Quota.debt vs t.dual C

variable {vs : List V} {C D : Side V}
theorem Sync.symm (h : Sync vs s t) : Sync vs t s :=
  ⟨fun e => (h.load e).symm,fun C => (h.debt C).symm⟩
theorem Sync.bank (u : Sync i.vs s t) (C : Side V) : i.bank s C=i.bank t C := by
  rw [Instance.bank,Instance.bank,u.debt]
theorem Sync.burns (u : Sync i.vs s t) (C : Side V) : i.burning s C=i.burning t C := by
  rw [Instance.burning,Instance.burning,u.bank]

theorem Sync.still (h : Sync vs s t) (k : m.dt=0) : Sync vs (m.apply s) t := by
  constructor
  · intro e;rw [Move.update,k,Rat.zero_mul,Rat.zero_add,h.load]
  · intro C
    change Quota.debt vs ((m.piece s).lots++s.dual) C = _
    unfold Quota.debt
    rw [sum_append]
    have z : sumOn (m.piece s).lots (fun u => if inside vs u.side C then u.amount else 0)=0 := by
      rw [Move.piece,Segment.lots,sum_map]
      simp only [k,ite_self,all_zero]
    rw [z,Rat.zero_add];exact h.debt C

theorem Sync.advance (u : Sync vs s t) (d : m.dt=n.dt) (p : (m.active s).Perm (n.active t)) :
    Sync vs (m.apply s) (n.apply t) := by
  have a : (m.piece s).lots.Perm (n.piece t).lots := by
    unfold Move.piece Segment.lots;dsimp only;rw [d];exact p.map _
  constructor
  · intro e
    change Quota.load ((m.piece s).lots++s.dual) e =
      Quota.load ((n.piece t).lots++t.dual) e
    unfold Quota.load
    rw [sum_append,sum_append,sum_perm a]
    exact congrArg (_+·) (u.load e)
  · intro C
    change Quota.debt vs ((m.piece s).lots++s.dual) C =
      Quota.debt vs ((n.piece t).lots++t.dual) C
    unfold Quota.debt
    rw [sum_append,sum_append,sum_perm a]
    exact congrArg (_+·) (u.debt C)

theorem no_cross (h : m.Legal s i) (p : 0<m.dt) (c : C ∈ m.active s)
    {e : Edge V} (tight : Quota.load s.dual e=i.c e) : C e.1=C e.2 := by
  by_cases f : C e.1=C e.2
  · exact f
  have w : 1 ≤ m.rate s e := speed_lower ⟨C,c,by unfold crosses;grind⟩
  have x := Rat.mul_pos p (show 0 < m.rate s e by grind)
  have a := h.safe e
  grind

theorem agreeBlock (u : Sync i.vs s t) (v : i.Accurate t)
    (h : m.Legal s i) (p : 0<m.dt) (c : C ∈ m.active s) (e : D ∈ t.groups) :
    ∀ x y, D x=true → D y=true → C x=C y := by
  apply v.parts.paths _ e C
  intro f q;apply no_cross h p c
  rw [u.load,v.tight _ q]

theorem commonPoint (u : Sync i.vs s t) (hs : i.Accurate s) (ht : i.Accurate t)
    (a : m.Legal s i) (p : 0<m.dt) (b : n.Legal t i) (q : 0<n.dt)
    (c : C ∈ m.active s) (e : D ∈ n.active t)
    {v : V} (x : C v=true) (y : D v=true) : C=D := by
  have onC := agreeBlock u ht a p c (List.mem_filter.mp e).1
  have onD := agreeBlock u.symm hs b q e (List.mem_filter.mp c).1
  funext z
  have t₁ := onC v z y
  have t₂ := onD v z x
  exact Bool.eq_iff_iff.mpr ⟨fun k => (t₂ k).symm.trans y,fun k => (t₁ k).symm.trans x⟩

theorem included_union (l : Parts V) (x : V) :
    l.foldr join (fun _ => false) x=true ↔ ∃ C ∈ l, C x=true := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldr_cons,join,Bool.or_eq_true,ih,List.mem_cons]
    constructor
    · rintro (m|⟨C,t,k⟩)
      · exact ⟨a,.inl rfl,m⟩
      · exact ⟨C,.inr t,k⟩
    · rintro ⟨C,t,m⟩
      rcases t with rfl|t
      · exact .inl m
      · exact .inr ⟨C,t,m⟩

theorem active_sync (z : i.Input) (u : Sync i.vs s t) (hs : i.Accurate s) (ht : i.Accurate t)
    (a : m.Legal s i) (p : 0<m.dt) (b : n.Legal t i) (q : 0<n.dt) :
    m.active s ⊆ n.active t := by
  intro C c
  by_cases k : C ∈ n.active t
  · exact k
  let l := (n.off t).filter (fun D => inside i.vs D C)
  have h (x : V) : C x=true ↔ ∃ D ∈ l, D x=true := by
    constructor
    · intro f
      obtain ⟨D,r,d⟩ := ht.parts.parts.find x
      have burn : n.burn D=false := by
        by_cases w : n.burn D=true
        · have v : D ∈ n.active t := List.mem_filter.mpr ⟨r,w⟩
          have e := commonPoint u hs ht a p b q c v f d
          exact False.elim (k (e.symm ▸ v))
        · grind
      have contained : Growth.contained D C := fun v t₀ =>
        (agreeBlock u ht a p c r x v d t₀).symm.trans f
      have m₁ : D ∈ n.off t := List.mem_filter.mpr ⟨r,by simp [burn]⟩
      exact ⟨D,List.mem_filter.mpr ⟨m₁,(inside_full z.full _ _).mpr contained⟩,d⟩
    · rintro ⟨D,k,p⟩
      exact ((inside_full z.full _ _).mp (List.mem_filter.mp k).2) x p
  have eq : C = l.foldr join (fun _ => false) := by
    funext x;exact Bool.eq_iff_iff.mpr ((h x).trans (included_union l x).symm)
  have sat := saturation_union ht.dual l (fun D m => b.sleep _ (List.mem_filter.mp m).1)
  have w : Saturated i.vs i.root i.p t.dual i.lam C := eq.symm ▸ sat
  have room := a.room _ c w.1
  rw [u.bank,Instance.bank,w.2] at room
  grind

theorem active_pair (z : i.Input) (u : Sync i.vs s t) (hs : i.Accurate s) (ht : i.Accurate t)
    (a : m.Legal s i) (p : 0<m.dt) (b : n.Legal t i) (q : 0<n.dt) :
    (m.active s).Perm (n.active t) := by
  have l := active_sync z u hs ht a p b q
  have r := active_sync z u.symm ht hs b q a p
  exact (List.perm_ext_iff_of_nodup (hs.parts.parts.nodup.filter _)
    (ht.parts.parts.nodup.filter _)).mpr (fun _ => ⟨fun x => l x,fun x => r x⟩)

theorem duration_le (u : Sync i.vs s t) (a : m.Legal s i) (b : n.Legal t i) (q : 0<n.dt)
    (p : (m.active s).Perm (n.active t)) : m.dt ≤ n.dt := by
  cases k : n.paid with
  | none =>
    obtain ⟨C,w,h,y⟩ := b.full k q
    rw [y,←u.bank]
    exact a.room _ (p.mem_iff.mpr w) h
  | some e =>
    obtain ⟨h,f⟩ := b.edge _ k
    have g : m.rate s e = n.rate t e := sum_perm p _
    have t := a.safe e
    rw [g,u.load] at t
    apply Rat.le_of_mul_le_mul_right _ h
    grind
end Offline2087.Growth
