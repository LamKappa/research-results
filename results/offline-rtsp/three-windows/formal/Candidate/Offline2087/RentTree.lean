import Candidate.Offline2087.LaminarRent
namespace Offline2087.Rent.Ground
open OnlineRTSP OnlineRTSP.Network
variable {V : Type} [DecidableEq V] {a : Ground V} {p : Marking V} {t u : Rat}
    {k x y : V} {e : Edge V} {s : Payment V} {l : List (Payment V)} {c : Circle.Cell}

theorem Sound.price (d : a.Sound) (r : Recognized a.W [a.root] a.root p)
    (n : Nat) (sz : p.free.length=n) (origin : t∈a.support) (pos : 0≤t)
    (cap : a.separated p t) :
    ∃ l, a.File p t l ∧
      sumOn (kruskal a.W a.root (fare a.d) n p) (fare a.d) =
        t*(n:Rat)+2*Rent.total l := by
  induction n generalizing t p with
  | zero =>
    refine ⟨[],⟨?_,?_,?_,?_⟩,?_⟩
    · intro s m;contradiction
    · intro s m;contradiction
    · intro s m;contradiction
    · intro e _
      change 2*0≤_
      rw [Rat.mul_zero];exact d.free _ _
    · change (0:Rat)=t*0+2*0
      grind
  | succ n ih =>
    obtain ⟨e,pick,m,sep,flat⟩ := step_selected r sz (fare a.d)
    obtain ⟨next,num⟩ := linked r m sep
    let u := fare a.d e
    let q := link a.root p e
    have mono : t≤u := cap e m sep
    have after : a.separated q u :=
      fun v j k => flat v j (remains_different a.root p e v k)
    have join (x y : V) (h : p.label x=p.label y) : q.label x=q.label y := by
      simp only [q,link,h]
    have src : u∈a.support :=
      List.mem_append_left _ (.tail _ (List.mem_map.mpr
        ⟨e,in_complete.mpr ⟨d.included m.1,d.included m.2⟩,rfl⟩))
    obtain ⟨l,z,k⟩ := ih next (by omega) src (Rat.le_trans pos mono) after
    rw [kruskal,pick]
    change ∃ L, a.File p t L ∧ u+sumOn (kruskal a.W a.root (fare a.d) n q) _=_
    change sumOn (kruskal a.W a.root (fare a.d) n q) _=_ at k
    by_cases b : t<u
    · refine ⟨a.span p t u++l,z.push d r origin pos b flat join,?_⟩
      rw [k,add_total,Rat.natCast_add,Rat.natCast_ofNat]
      have w := a.width p t u
      rw [sz,Rat.natCast_add,Rat.natCast_ofNat] at w;grind
    · have same : t=u := by grind
      refine ⟨l,⟨z.family,z.legal,fun s g => z.back mono join g,?_⟩,?_⟩
      · intro v j;rw [same];exact z.load v j
      · rw [k,Rat.natCast_add,Rat.natCast_ofNat];grind

def tree (a : Ground V) := spanning a.W a.root (fare a.d)
theorem Sound.growth (d : a.Sound) :
    ∃ l, Laminar l ∧ (∀ s∈l, a.Legal s) ∧
      sumOn a.tree (fare a.d) = 2*Rent.total l ∧
      ∀ e, Within a.xs e → Rent.load l e≤fare a.d e := by
  have v := start_valid (r:=a.root) (roots:=[a.root]) (.head _)
    (show [a.root]⊆a.W from fun _ m => (List.mem_singleton.mp m).symm ▸ d.root) d.clean
  have m : 0 ∈ a.support := List.mem_append_left _ (.head _)
  obtain ⟨l,q,k⟩ := d.price v _ rfl m Rat.le_refl (fun _ _ _ => a.d.pos ..)
  rw [Rat.zero_mul,Rat.zero_add] at k
  refine ⟨l,q.family,q.legal,k,?_⟩
  intro e w
  have p := q.load e w
  rw [initial] at p;grind

theorem unique {r : V} {p : Marking V} {W : List V} (v : Recognized W [r] r p)
    (n : Nat) (sz : p.free.length=n) (d : Space V) :
    let g := kruskal W r (fare d) n p
    g.Nodup ∧ ∀ e ∈ g, different p e := by
  induction n generalizing p with
  | zero => exact ⟨List.nodup_nil,fun _ m => False.elim (by contradiction)⟩
  | succ n ih =>
    obtain ⟨e,x,m,t,_⟩ := step_selected v sz (fare d)
    obtain ⟨z,u⟩ := linked v m t
    obtain ⟨k,h⟩ := ih z (by omega)
    rw [kruskal,x]
    refine ⟨List.nodup_cons.mpr ⟨?_,k⟩,?_⟩
    · intro p₀
      have w := h e p₀
      unfold different link lose Network.keep at w;grind
    · intro i b
      rcases List.mem_cons.mp b with rfl|a
      · exact t
      · exact remains_different _ _ _ _ (h _ a)

theorem Sound.edges (d : a.Sound) :
    a.tree.Nodup ∧ Local a.W a.tree ∧ Covers a.W [a.root] a.tree := by
  have i : [a.root] ⊆ a.W := fun _ m => (List.mem_singleton.mp m).symm ▸ d.root
  have q := rooted_spans (.head _) i d.clean (fare a.d)
  exact ⟨(unique (start_valid (.head _) i d.clean) _ rfl a.d).1,q.1,q.2.2⟩
end Offline2087.Rent.Ground
