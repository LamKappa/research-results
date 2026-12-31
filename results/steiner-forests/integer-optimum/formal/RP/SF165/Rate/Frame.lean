import RP.SF165.Rate.Chart

/-! The thirteen root charts, with irrelevant Boolean coordinates repeated. -/
namespace R65.Rate

structure Frame where
  root0_0 : Checked .ordinary (tri ⟨0,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩)
  root1_0 : Checked .priority (tri ⟨0,0⟩ ⟨grid 444609645772800,0⟩ ⟨grid 444609645772800,grid 134217728000000⟩)
  root1_1 : Checked .priority (tri ⟨0,0⟩ ⟨0,grid 134217728000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩)
  root1_2 : Checked .priority (tri ⟨0,grid 134217728000000⟩ ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩)
  root1_3 : Checked .priority (tri ⟨0,grid 134217728000000⟩ ⟨0,grid 268435456000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩)
  root2_0 : Checked .high (tri ⟨grid 444609645772800,grid 268435456000000⟩ ⟨grid 550829555712000,grid 268435456000000⟩ ⟨grid 550829555712000,grid 268435456000000⟩)
  root3_0 : Checked .capOrd (tri ⟨grid 550829555712000,grid 268435456000000⟩ ⟨grid 550829555712000,grid 268435456000000⟩ ⟨grid 550829555712000,grid 268435456000000⟩)
  root4_0 : Checked .highPri (tri ⟨grid 444609645772800,0⟩ ⟨grid 550829555712000,0⟩ ⟨grid 550829555712000,grid 134217728000000⟩)
  root4_1 : Checked .highPri (tri ⟨grid 444609645772800,0⟩ ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 550829555712000,grid 134217728000000⟩)
  root4_2 : Checked .highPri (tri ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 550829555712000,grid 134217728000000⟩ ⟨grid 550829555712000,grid 268435456000000⟩)
  root4_3 : Checked .highPri (tri ⟨grid 444609645772800,grid 134217728000000⟩ ⟨grid 444609645772800,grid 268435456000000⟩ ⟨grid 550829555712000,grid 268435456000000⟩)
  root5_0 : Checked .capPri (tri ⟨grid 550829555712000,0⟩ ⟨grid 550829555712000,grid 134217728000000⟩ ⟨grid 550829555712000,grid 134217728000000⟩)
  root5_1 : Checked .capPri (tri ⟨grid 550829555712000,grid 134217728000000⟩ ⟨grid 550829555712000,grid 268435456000000⟩ ⟨grid 550829555712000,grid 268435456000000⟩)

private def reframe {k : Kind} {p q : Patch} (z : Checked k p) (h : ∀ i,p i=q i) :
    Checked k q := ⟨z.tree,(funext h : p=q) ▸ z.valid⟩

set_option maxHeartbeats 1000000 in
def Frame.toAtlas (A : Frame) : Atlas where
  chart
    | .ordinary,true,true => reframe A.root0_0 (by decide +kernel)
    | .ordinary,true,false => reframe A.root0_0 (by decide +kernel)
    | .ordinary,false,true => reframe A.root0_0 (by decide +kernel)
    | .ordinary,false,false => reframe A.root0_0 (by decide +kernel)
    | .priority,true,true => reframe A.root1_1 (by decide +kernel)
    | .priority,true,false => reframe A.root1_0 (by decide +kernel)
    | .priority,false,true => reframe A.root1_3 (by decide +kernel)
    | .priority,false,false => reframe A.root1_2 (by decide +kernel)
    | .high,true,true => reframe A.root2_0 (by decide +kernel)
    | .high,true,false => reframe A.root2_0 (by decide +kernel)
    | .high,false,true => reframe A.root2_0 (by decide +kernel)
    | .high,false,false => reframe A.root2_0 (by decide +kernel)
    | .capOrd,true,true => reframe A.root3_0 (by decide +kernel)
    | .capOrd,true,false => reframe A.root3_0 (by decide +kernel)
    | .capOrd,false,true => reframe A.root3_0 (by decide +kernel)
    | .capOrd,false,false => reframe A.root3_0 (by decide +kernel)
    | .highPri,true,true => reframe A.root4_1 (by decide +kernel)
    | .highPri,true,false => reframe A.root4_0 (by decide +kernel)
    | .highPri,false,true => reframe A.root4_3 (by decide +kernel)
    | .highPri,false,false => reframe A.root4_2 (by decide +kernel)
    | .capPri,true,true => reframe A.root5_0 (by decide +kernel)
    | .capPri,true,false => reframe A.root5_0 (by decide +kernel)
    | .capPri,false,true => reframe A.root5_1 (by decide +kernel)
    | .capPri,false,false => reframe A.root5_1 (by decide +kernel)

end R65.Rate
