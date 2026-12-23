import Candidate.GroupClosure
namespace OnlineRTSP.Geo
open Network
variable {V : Type} [DecidableEq V] {d : Space V} {se : List (Ball V)}
    {pool : List V} {a b c : Ball V} {s t u : Stage V} {δ endTime : Rat}
variable {x y o : V} {K : Rat} {l : List V}


def externalUse (d : Space V) (se : List (Ball V)) (s t : Stage V) (o : V) (g : Graph V) :=
  sumOn (g.flatMap (outerEdge d se s t o)) (fare d)

theorem Geometry.outer_walk (h : Geometry d pool o se s t K) {targets march : List V}
    (mx : x ∈ pool) (sub : l ⊆ pool) (endAt : endpoint x l=o)
    (prefixEnd : endpoint o march=project d se t o x) (root : o ∈ targets)
    (keep : ∀ y ∈ targets, y ∈ o::march ∨ ∃ z ∈ x::l, project d se t o z=y) :
    ∃ path, endpoint o path=o ∧ targets ⊆ o::path ∧
      length d o path ≤ length d o march+
        externalUse d se s t o (moves x l)+2*linkSum d pool se s t o := by
  let g := (moves x l).flatMap (outerEdge d se s t o)
  let z := moves o march++g
  let k := unitedLinks d pool se s t o
  have e := h.outer (moves_local mx sub)
  have par (c : V → Bool) (u : ConstantOn c k) : flips c z=false := by
    have r := e.path c u
    rw [endAt,atRoot] at r
    rw [flips_add,flip_path,prefixEnd,r]
    exact (show ∀ a b : Bool, ((a ^^ b) ^^ (b ^^ a))=false by decide) _ _
  have conn (c : V → Bool) (u : ConstantOn c k) (b : ConstantOn c z) :
      ∀ y ∈ targets, c y=c o := by
    obtain ⟨left,right⟩ := (constant_join ..).mp b
    have ⟨stay,always⟩ := unchanged c left
    rw [prefixEnd] at stay
    intro y m
    rcases keep y m with inP|⟨w,r,rfl⟩
    · exact always _ inP
    · exact (e.constant c u right _ r).trans stay
  obtain ⟨line,finish,order,cost⟩ := lifted_walk d (g:=z) (k:=k) root par conn
  refine ⟨line,finish,order,?_⟩
  unfold z k at cost
  rw [sum_append,link_bill] at cost
  exact cost

theorem Geometry.outer_order (h : Geometry d pool o se s t K) {targets march : List V}
    (nd : targets.Nodup)
    (mx : x ∈ pool) (sub : l ⊆ pool) (endAt : endpoint x l=o)
    (prefixEnd : endpoint o march=project d se t o x) (root : o ∈ targets)
    (keep : ∀ y ∈ targets, y ∈ o::march ∨ ∃ z ∈ x::l, project d se t o z=y) :
    ∃ path, (o::path).Perm targets ∧
      via d o o path ≤ length d o march+
        externalUse d se s t o (moves x l)+2*linkSum d pool se s t o := by
  obtain ⟨p,z,c,u⟩ := h.outer_walk mx sub endAt prefixEnd root keep
  have sub : targets.erase o ⊆ p := by
    intro v m
    exact (List.mem_cons.mp (c (List.mem_of_mem_erase m))).resolve_left (nd.mem_erase_iff.mp m).1
  have ⟨order,v⟩ := record_route d o o (nd.erase o) sub z
  exact ⟨_,(order.cons o).trans (List.perm_cons_erase root).symm,Rat.le_trans v u⟩

theorem Geometry.full_backbone (h : Geometry d pool o se s t K) (sub : l ⊆ pool)
    (cover : pool ⊆ o::l) (last : endpoint o l=o) :
    ∃ path, (o::path).Perm (backbone d pool se t o) ∧
      via d o o path ≤ externalUse d se s t o (moves o l)+2*linkSum d pool se s t o := by
  have hit : o ∈ backbone d pool se t o := back_iff.mpr ⟨h.assembly.root,atRoot ..⟩
  have q : endpoint o []=project d se t o o := (atRoot ..).symm
  have k := h.outer_order (h.nd.filter _) h.assembly.root sub last q hit (fun y m =>
    .inr ⟨y,cover (back_iff.mp m).1,(back_iff.mp m).2⟩)
  simpa only [empty_length,Rat.zero_add,backbone] using k

end OnlineRTSP.Geo
