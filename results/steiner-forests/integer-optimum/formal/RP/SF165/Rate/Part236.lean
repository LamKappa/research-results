import RP.SF165.Rate.Limits
import RP.SF165.Rate.Seal
import RP.SF165.Rate.Market056
import RP.SF165.Rate.Critical119

namespace R65.Rate.Tables
open R65.Rate.Fast
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

-- p3.dat line 467
def table236_0 : Bank :=
  [⟨0,0,grid 4172695969737,grid 214748,grid 318028101404380,[],[(1,268435456000000)],[]⟩,
   ⟨0,0,grid 4172695969737,-grid 29035818840944,grid 288992282348688,[],[(0,268435456000000)],[]⟩,
   ⟨0,0,grid 4172695969737,-grid 93138480324065,grid 224889620865567,[],[(0,268435456000000)],[]⟩,
   ⟨0,0,grid 4172695969737,-grid 121957968861374,grid 196070132328258,[],[(0,268435456000000)],[]⟩,
   ⟨0,0,grid 4172695969737,grid 214748,grid 339726583532688,[],[(0,268435456000000)],[]⟩,
   ⟨0,0,grid 4172695969737,-grid 64102661268373,grid 275623922049567,[],[(0,268435456000000)],[]⟩,
   ⟨0,0,grid 4172695969737,-grid 92922149805682,grid 246804433512258,[],[(0,268435456000000)],[]⟩,
   ⟨0,0,grid 4172695969737,grid 214748,grid 275623922049567,[],[(0,268435456000000)],[]⟩,
   ⟨0,0,grid 4172695969737,-grid 28819488322561,grid 246804433512258,[],[(0,268435456000000)],[]⟩,
   ⟨0,0,grid 4172695969737,grid 214748,grid 135539397803318,[],[(0,268435456000000)],[]⟩,
   ⟨0,0,grid 132563404815876,grid 214748,grid 318028101404380,[],[],[]⟩,
   ⟨0,0,grid 132563404815876,-grid 29035818840944,grid 288992282348688,[],[],[]⟩,
   ⟨0,0,grid 132563404815876,-grid 93138480324065,grid 224889620865567,[],[],[]⟩,
   ⟨0,0,grid 132563404815876,-grid 121957968861374,grid 196070132328258,[],[],[]⟩,
   ⟨0,0,grid 183297705999876,-grid 29035818840944,grid 288992282348688,[],[],[]⟩,
   ⟨0,0,grid 183297705999876,-grid 93138480324065,grid 224889620865567,[],[],[]⟩,
   ⟨0,0,grid 183297705999876,-grid 121957968861374,grid 196070132328258,[],[],[]⟩,
   ⟨0,0,grid 183297705999876,-grid 93138480324065,grid 224889620865567,[],[],[]⟩,
   ⟨0,0,grid 183297705999876,-grid 121957968861374,grid 196070132328258,[],[],[]⟩,
   ⟨0,0,grid 134795649342048,-grid 121957968861374,grid 196070132328258,[],[],[]⟩]
def cell236 : Cell := ⟨false,true,tri table236_0 table236_0 table236_0⟩
def patch236 : Patch := (tri ⟨grid 550829555712000,grid 268435456000000⟩ ⟨grid 550829555712000,grid 268435456000000⟩ ⟨grid 550829555712000,grid 268435456000000⟩)
def guard236 : Three Limits := tri ⟨market170,critical359⟩ ⟨market170,critical359⟩ ⟨market170,critical359⟩
theorem setup236 : PatchOK .capOrd patch236 cell236.low ∧ ∀ i, BankOK .capOrd (cell236.price i) := by decide +kernel
theorem couple236_00 : pairChecks .capOrd patch236 guard236 cell236 (0,0) = true := by decide +kernel
theorem couple236_01 : pairChecks .capOrd patch236 guard236 cell236 (0,1) = true := by decide +kernel
theorem couple236_02 : pairChecks .capOrd patch236 guard236 cell236 (0,2) = true := by decide +kernel
theorem couple236_11 : pairChecks .capOrd patch236 guard236 cell236 (1,1) = true := by decide +kernel
theorem couple236_12 : pairChecks .capOrd patch236 guard236 cell236 (1,2) = true := by decide +kernel
theorem couple236_22 : pairChecks .capOrd patch236 guard236 cell236 (2,2) = true := by decide +kernel
theorem tested236 : Evidence .capOrd patch236 guard236 cell236 := ⟨setup236,couple236_00,couple236_01,couple236_02,couple236_11,couple236_12,couple236_22⟩
def part236 : Checked .capOrd patch236 :=
  sealCell .capOrd cell236 ⟨grid 550829555712000,grid 268435456000000⟩ ⟨grid 550829555712000,grid 268435456000000⟩ ⟨grid 550829555712000,grid 268435456000000⟩ false (grid 550829555712000)
    market170 market170 market170 critical359 critical359 critical359
    tested236 (by decide +kernel) (by decide +kernel)
    marketOk170 marketOk170 marketOk170 criticalOk359 criticalOk359 criticalOk359

end R65.Rate.Tables
