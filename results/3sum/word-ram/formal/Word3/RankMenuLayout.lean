import Word3.RankSearchRam
import Word3.RankPackedCode
import Word3.RankWriter
import Word3.RankBatchRam

/-!
The linearized menu array. The row number determines the extension-field
pair in exactly the order used by pick. A row occupies d consecutive words.
-/

namespace Word3.Rank.FieldRam
open Packed Scalar DotRam
variable {p d K : ℕ} [hp : Fact p.Prime]

def fieldCount (p d K : ℕ) := p^(extensionDegree p d K)
def height (p d K : ℕ) := (fieldCount p d K)^2
def length (p d K : ℕ) := height p d K * d

def atRow (p d K j : ℕ) : Index p d K :=
  let a := extensionDegree p d K
  (unpack p a (j / p^a),unpack p a (j % p^a))

def atWord (p d K j : ℕ) : ℕ :=
  let a := extensionDegree p d K
  coeff p a (search p a) (j/d/p^a) ((j/d)%p^a) (j%d)

theorem row_order (p d K : ℕ) [hp : Fact p.Prime] :
    order p d K = (List.range (height p d K)).map (atRow p d K) := by
  let a := extensionDegree p d K
  let Q := p^a
  have hQ : 0 < Q := Nat.pow_pos hp.out.pos
  rw [order,allWords_numeric]
  change ((List.range Q).map (unpack p a)).flatMap
    (fun u => ((List.range Q).map (unpack p a)).map (Prod.mk u)) =
      (List.range (Q^2)).map (atRow p d K)
  rw [sq,pairs_range,List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro u _
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro v hv
  have hv' := List.mem_range.mp hv
  change (unpack p a u,unpack p a v) =
    (unpack p a ((u*Q+v)/Q),unpack p a ((u*Q+v)%Q))
  rw [Nat.add_comm (u*Q),Nat.add_mul_div_right _ _ hQ,Nat.div_eq_of_lt hv',
    Nat.zero_add,Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv']

theorem row_entry (p d K j : ℕ) [hp : Fact p.Prime] (i : Fin d) :
    atWord p d K (j*d+i.val) = (wordVector p d K (atRow p d K j) i).val := by
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  rw [atWord]
  rw [Nat.add_comm (j*d),Nat.add_mul_div_right _ _ hd,Nat.div_eq_of_lt i.isLt,
    Nat.zero_add,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt i.isLt,coeff_eq (degree_pos p d K),
    selected_eq]
  unfold wordVector
  rw [Rows.coefficients_value,Rows.read_vec,Rows.read_vec,Rows.read_vec]
  rfl

theorem length_bound (K d : ℕ) : length p d K ≤ (scale p K d)^3 := by
  unfold length height fieldCount
  rw [show (3:ℕ) = 2+1 from rfl,pow_succ (scale p K d) 2]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (degree_upper p d K) _) (dimension_le K d)

def prepared (p K : ℕ) [Fact p.Prime] : Context ℕ where
  size := scale p K
  two := scale_two K
  lo := 2
  ready d m := m 0 = d ∧ m 1 = ↑(search p (extensionDegree p d K))
  move := fun h he => ⟨(he 0 (by decide)).trans h.1,(he 1 (by decide)).trans h.2⟩

def argD (p K : ℕ) [Fact p.Prime] : Calc (prepared p K) id :=
  Calc.reg _ 0 1 (by change (0:ℕ) < 2;decide) (fun _ _ h => h.1) (fun d => by
    rw [pow_one];exact dimension_le K d)

def argB (p K : ℕ) [Fact p.Prime] :
    Calc (prepared p K) (fun d => search p (extensionDegree p d K)) :=
  Calc.reg _ 1 1 (by change (1:ℕ) < 2;decide) (fun _ _ h => h.2) (fun d => by
    rw [pow_one]
    exact (search_spec p (degree_pos p d K)).1.le.trans (degree_upper p d K))

def prepField (p K : ℕ) [Fact p.Prime] : Degree (prepared p K) p :=
  setup p K (argD p K) (fun _ => le_rfl)

def lengthCode (p K : ℕ) [Fact p.Prime] :
    Calc (prepared p K) (fun d => length p d K) :=
  let q := (prepField p K).size
  ((q.mul q).mul (argD p K)).congr fun _ => by rw [length,height,sq];rfl

def termCode (p K a : ℕ) [hprime : Fact p.Prime] (ha : (prepared p K).lo ≤ a) :
    Calc (iterCtx (prepared p K) (fun d => length p d K) (fun _ _ => 0) a ha)
      (fun y => atWord p y.1 K y.2.val) :=
  let N := fun d => length p d K
  let V := fun _ _ : ℕ => 0
  let f := (prepField p K).under N V a ha
  let d := (argD p K).under N V a ha
  let b := (argB p K).under N V a ha
  let j := (lengthCode p K).index V a ha
  have hd : ∀ y : Points N, 0 < y.1 := by
    intro y
    have he := y.2.isLt
    unfold N length at he
    exact Nat.pos_of_ne_zero (by
      intro hz
      have : height p y.1 K * y.1 = 0 := by rw [hz,mul_zero]
      omega)
  have hq : ∀ y, 0 < p^(f.len y) := fun _ => Nat.pow_pos hprime.out.pos
  let row := j.div d
  f.coeffCode b (row.div f.size) (row.mod f.size hq) (j.mod d hd)

def start (p K : ℕ) [Fact p.Prime] := 17 + (builder p K).span

def writer (p K : ℕ) [Fact p.Prime] :
    Writer (prepared p K) (fun d => length p d K) (fun d => atWord p d K) (start p K) :=
  have ha : (prepared p K).lo ≤ start p K := (by change 2 ≤ 17 + _;omega)
  writeArray (lengthCode p K) _ _ ha (termCode p K _ ha)

end Word3.Rank.FieldRam
