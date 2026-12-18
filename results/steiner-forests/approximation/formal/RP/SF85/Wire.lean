import RP.SF85.IdCode
namespace R85.Wire
open R85.Matrix
variable {m d b l : ℕ}

def term (t : Id (Fin m) (Fin d) × ℚ) := key t.1 ++ rat t.2
def expr (e : Form (Id (Fin m) (Fin d))) := rat e.base ++ many term e.terms
def row (r : Line (Id (Fin m) (Fin d))) := expr r.left ++ expr r.right
def table (p : Problem (Fin m) (Fin d)) := expr p.minimize ++ many row p.rows

theorem term_sep : Separate (term (m:=m) (d:=d)) := by
  rintro ⟨x,c⟩ ⟨y,e⟩ p q h
  simp only [term,List.append_assoc] at h
  obtain ⟨rfl,he⟩ := key_sep h
  obtain ⟨rfl,rfl⟩ := rat_sep he
  exact ⟨rfl,rfl⟩

theorem expr_sep : Separate (expr (m:=m) (d:=d)) := by
  rintro ⟨x,c⟩ ⟨y,e⟩ p q h
  simp only [expr,List.append_assoc] at h
  obtain ⟨rfl,he⟩ := rat_sep h
  obtain ⟨rfl,rfl⟩ := many_sep term_sep he
  exact ⟨rfl,rfl⟩

theorem row_sep : Separate (row (m:=m) (d:=d)) := by
  rintro ⟨x,c⟩ ⟨y,e⟩ p q h
  simp only [row,List.append_assoc] at h
  obtain ⟨rfl,he⟩ := expr_sep h
  obtain ⟨rfl,rfl⟩ := expr_sep he
  exact ⟨rfl,rfl⟩

theorem table_sep : Separate (table (m:=m) (d:=d)) := by
  rintro ⟨x,c⟩ ⟨y,e⟩ p q h
  simp only [table,List.append_assoc] at h
  obtain ⟨rfl,he⟩ := expr_sep h
  obtain ⟨rfl,rfl⟩ := many_sep row_sep he
  exact ⟨rfl,rfl⟩

theorem faithful : Function.Injective (table (m:=m) (d:=d)) := table_sep.injective

def charge (m d l b : ℕ) := idCost m d l + (4*b+7) + 1

theorem expr_size {x : Form (Id (Fin m) (Fin d))} (hx : x.fits b) (hk : x.depthOK l) :
    (expr x).length ≤ (1+x.terms.length)*charge m d l b := by
  have ht (t) (h : t ∈ x.terms) : (term t).length ≤ idCost m d l + (4*b+7) := by
    rw [term,List.length_append]
    have hh := hk _ h
    exact Nat.add_le_add ((key_size _).trans
      (by unfold idCost;omega)) (rat_size (hx.2 _ h))
  have h1 := many_size ht
  have h2 := rat_size hx.1
  rw [expr,List.length_append,add_mul,one_mul,charge]
  omega

theorem row_size {r : Line (Id (Fin m) (Fin d))} {w : ℕ}
    (hx : r.left.fits b ∧ r.right.fits b) (hk : r.left.depthOK l ∧ r.right.depthOK l)
    (hw : r.left.terms.length+r.right.terms.length ≤ w) :
    (row r).length ≤ (2+w)*charge m d l b := by
  rw [row,List.length_append]
  refine (Nat.add_le_add (expr_size hx.1 hk.1) (expr_size hx.2 hk.2)).trans ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by omega)

def volume (m d l b w a : ℕ) :=
  (1+m)*charge m d l b + (1+a*((2+w)*charge m d l b+1))

theorem table_size {p : Problem (Fin m) (Fin d)} {w a : ℕ}
    (hx : p.fits b) (hk : IdLimit l p.rows ∧ p.minimize.depthOK l)
    (hw : Matrix.Width w p.rows) (ho : p.minimize.terms.length=m) (hr : p.rows.length ≤ a) :
    (table p).length ≤ volume m d l b w a := by
  have h1 := expr_size hx.1 hk.2
  rw [ho] at h1
  have h2 := many_size (fun r h => row_size (hx.2 r h) (hk.1 _ h) (hw _ h))
  rw [table,List.length_append,volume]
  exact Nat.add_le_add h1 (h2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hr) _))
end R85.Wire

namespace R85.Input.Sparse
variable {n : ℕ} (a : Instance n)

def encode := Wire.table (program a)

theorem distinct (p : Matrix.Problem a.ID a.Name) :
    Wire.table p=encode a ↔ p=program a :=
  Wire.faithful.eq_iff

theorem objective_size : (program a).minimize.terms.length = a.edges.length := by
  have hm : (program a).minimize=Matrix.total a.core Matrix.Id.original := by
    rw [program,Solver.program];split
    · split <;> rfl
    rfl
  simp [hm,Matrix.total,Matrix.Form.sum,Instance.ID]

theorem bit_size : ∃ c : ℕ, ∀ {k} (b : Instance k),
    (encode b).length ≤ Wire.volume b.edges.length b.needs.length depth (bitLimit b)
        (extent b^2) (c*extent b^2) := by
  obtain ⟨c,h⟩ := printed
  exact ⟨c,fun b => Wire.table_size (all_coefficients b) (Matrix.output_limit b.core)
    (shape b).2 (objective_size b) (h b).1⟩
end R85.Input.Sparse
