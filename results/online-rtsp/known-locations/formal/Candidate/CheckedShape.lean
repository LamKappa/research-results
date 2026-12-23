import Candidate.SmartRows
namespace OnlineRTSP.Deterministic.Columns
variable {A B C : Type} {l : List A} {w : List B} {f g : A→Nat}
    {i j k p u v x y z h n m : Nat}
variable {F : A→Record16} {G : B→Record16} {c : List Coord}

structure Sealed (l : List A) (F : A→Record16) (v : Sheet) : Prop where
  ready : ∀ a∈l,covered (F a)=true
  precise : rolls l F=v

theorem bindRows {s : Sheet} (ok : l.all (fun p => covered (F p))=true)
    (q : rolls l F=s) : Sealed l F s := ⟨List.all_eq_true.mp ok,q⟩

structure CoverPair (a : Area) (Q : Rat) (s t : Sheet) : Prop where
  vert : Sealed a.corners (atStatus Q) s
  ray : Sealed (rays a) Ray.raw t

structure Rows (l : List Fee) (s : Sheet) (p : Nat) : Prop where
  shape : Sealed l Fee.line s
  alive : l≠[]
  charges : cashAt l p=true

variable {o : List Nat} {Q : Rat} {r : Request} {a : Area} {s t q : Sheet}

theorem Sealed.pay {i v : Nat} {x : A}
    (h : Sealed l F s) (d : Sealed w G t) (test : s.tests t v=true) (hit : l[i]?=some x) :
    ∀ j∈w,scalarUpper (up16 (G j) (F x))≤priceAt (read v i) := by
  rw [←h.precise,←d.precise] at test
  exact sheet_prices h.ready d.ready test hit

def rowPair (s t q : Sheet) (u v : Nat) := s.tests q u && t.tests q v

theorem by_pair {x : Invoice}
    (area : CoverPair a Q s t) (entry : Rows (x.lines r o) q x.slots)
    (data : rowPair s t q x.vertices x.rays=true) :
    Supports a Q r o x := by
  have ⟨l0,r0⟩ := Bool.and_eq_true_iff.mp data
  refine ⟨fun m => enough entry.alive (area.vert.pay entry.shape l0 m),
    fun m => enough entry.alive (area.ray.pay entry.shape r0 m),?_⟩
  intro y j m
  have u := List.all_eq_true.mp entry.charges _ (read_visible m x.slots)
  exact enough entry.alive (fun k mk => of_decide_eq_true (List.all_eq_true.mp u k mk))

theorem by_rows {rows : List Invoice} {raw z : Nat}
    (h : rows.map Invoice.raw=unpackCombo 16 raw)
    (pay : Checks rows a z=true)
    (hit : ∀ e∈rows,Supports a Q r o e) (link : access r o=some raw) :
    selectedCheck a Q r o=true := by
  rw [selectedCheck,link]
  exact paid_check h hit pay

end OnlineRTSP.Deterministic.Columns

