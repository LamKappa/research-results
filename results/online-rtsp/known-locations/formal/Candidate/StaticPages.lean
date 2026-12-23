import Candidate.SparseAddress
namespace OnlineRTSP.Deterministic.Columns.Dispatch

set_option maxRecDepth 26000
set_option maxHeartbeats 1200000
def allMapr37 : Delivery := parcels37
def allMapr36 : Delivery := parcels36 ++ allMapr37
def allMapr35 : Delivery := parcels35 ++ allMapr36
def allMapr34 : Delivery := parcels34 ++ allMapr35
def allMapr33 : Delivery := parcels33 ++ allMapr34
def allMapr32 : Delivery := parcels32 ++ allMapr33
def allMapr31 : Delivery := parcels31 ++ allMapr32
def allMapr30 : Delivery := parcels30 ++ allMapr31
def allMapr29 : Delivery := parcels29 ++ allMapr30
def allMapr28 : Delivery := parcels28 ++ allMapr29
def allMapr27 : Delivery := parcels27 ++ allMapr28
def allMapr26 : Delivery := parcels26 ++ allMapr27
def allMapr25 : Delivery := parcels25 ++ allMapr26
def allMapr24 : Delivery := parcels24 ++ allMapr25
def allMapr23 : Delivery := parcels23 ++ allMapr24
def allMapr22 : Delivery := parcels22 ++ allMapr23
def allMapr21 : Delivery := parcels21 ++ allMapr22
def allMapr20 : Delivery := parcels20 ++ allMapr21
def allMapr19 : Delivery := parcels19 ++ allMapr20
def allMapr18 : Delivery := parcels18 ++ allMapr19
def allMapr17 : Delivery := parcels17 ++ allMapr18
def allMapr16 : Delivery := parcels16 ++ allMapr17
def allMapr15 : Delivery := parcels15 ++ allMapr16
def allMapr14 : Delivery := parcels14 ++ allMapr15
def allMapr13 : Delivery := parcels13 ++ allMapr14
def allMapr12 : Delivery := parcels12 ++ allMapr13
def allMapr11 : Delivery := parcels11 ++ allMapr12
def allMapr10 : Delivery := parcels10 ++ allMapr11
def allMapr9 : Delivery := parcels9 ++ allMapr10
def allMapr8 : Delivery := parcels8 ++ allMapr9
def allMapr7 : Delivery := parcels7 ++ allMapr8
def allMapr6 : Delivery := parcels6 ++ allMapr7
def allMapr5 : Delivery := parcels5 ++ allMapr6
def allMapr4 : Delivery := parcels4 ++ allMapr5
def allMapr3 : Delivery := parcels3 ++ allMapr4
def allMapr2 : Delivery := parcels2 ++ allMapr3
def allMapr1 : Delivery := parcels1 ++ allMapr2
def allMapr0 : Delivery := parcels0 ++ allMapr1
theorem allMapa0 : InsideAt 0 allMapr0 := by
  have h := book_self
  simp only [archive,List.append_assoc] at h
  exact h
theorem package0 : InsideAt 0 parcels0 := InsideAt.left (d:=parcels0) (e:=allMapr1) allMapa0
theorem allMapa1 : InsideAt 1 allMapr1 :=
  InsideAt.right (d:=parcels0) (e:=allMapr1) allMapa0 (by decide +kernel)
theorem package1 : InsideAt 1 parcels1 := InsideAt.left (d:=parcels1) (e:=allMapr2) allMapa1
theorem allMapa2 : InsideAt 2 allMapr2 :=
  InsideAt.right (d:=parcels1) (e:=allMapr2) allMapa1 (by decide +kernel)
theorem package2 : InsideAt 2 parcels2 := InsideAt.left (d:=parcels2) (e:=allMapr3) allMapa2
theorem allMapa3 : InsideAt 3 allMapr3 :=
  InsideAt.right (d:=parcels2) (e:=allMapr3) allMapa2 (by decide +kernel)
theorem package3 : InsideAt 3 parcels3 := InsideAt.left (d:=parcels3) (e:=allMapr4) allMapa3
theorem allMapa4 : InsideAt 4 allMapr4 :=
  InsideAt.right (d:=parcels3) (e:=allMapr4) allMapa3 (by decide +kernel)
theorem package4 : InsideAt 4 parcels4 := InsideAt.left (d:=parcels4) (e:=allMapr5) allMapa4
theorem allMapa5 : InsideAt 6 allMapr5 :=
  InsideAt.right (d:=parcels4) (e:=allMapr5) allMapa4 (by decide +kernel)
theorem package6 : InsideAt 6 parcels5 := InsideAt.left (d:=parcels5) (e:=allMapr6) allMapa5
theorem allMapa6 : InsideAt 8 allMapr6 :=
  InsideAt.right (d:=parcels5) (e:=allMapr6) allMapa5 (by decide +kernel)
theorem package8 : InsideAt 8 parcels6 := InsideAt.left (d:=parcels6) (e:=allMapr7) allMapa6
theorem allMapa7 : InsideAt 10 allMapr7 :=
  InsideAt.right (d:=parcels6) (e:=allMapr7) allMapa6 (by decide +kernel)
theorem package10 : InsideAt 10 parcels7 := InsideAt.left (d:=parcels7) (e:=allMapr8) allMapa7
theorem allMapa8 : InsideAt 12 allMapr8 :=
  InsideAt.right (d:=parcels7) (e:=allMapr8) allMapa7 (by decide +kernel)
theorem package12 : InsideAt 12 parcels8 := InsideAt.left (d:=parcels8) (e:=allMapr9) allMapa8
theorem allMapa9 : InsideAt 13 allMapr9 :=
  InsideAt.right (d:=parcels8) (e:=allMapr9) allMapa8 (by decide +kernel)
theorem package13 : InsideAt 13 parcels9 := InsideAt.left (d:=parcels9) (e:=allMapr10) allMapa9
theorem allMapa10 : InsideAt 46 allMapr10 :=
  InsideAt.right (d:=parcels9) (e:=allMapr10) allMapa9 (by decide +kernel)
theorem package46 : InsideAt 46 parcels10 := InsideAt.left (d:=parcels10) (e:=allMapr11) allMapa10
theorem allMapa11 : InsideAt 76 allMapr11 :=
  InsideAt.right (d:=parcels10) (e:=allMapr11) allMapa10 (by decide +kernel)
theorem package76 : InsideAt 76 parcels11 := InsideAt.left (d:=parcels11) (e:=allMapr12) allMapa11
theorem allMapa12 : InsideAt 110 allMapr12 :=
  InsideAt.right (d:=parcels11) (e:=allMapr12) allMapa11 (by decide +kernel)
theorem package110 : InsideAt 110 parcels12 := InsideAt.left (d:=parcels12) (e:=allMapr13) allMapa12
theorem allMapa13 : InsideAt 170 allMapr13 :=
  InsideAt.right (d:=parcels12) (e:=allMapr13) allMapa12 (by decide +kernel)
theorem package170 : InsideAt 170 parcels13 := InsideAt.left (d:=parcels13) (e:=allMapr14) allMapa13
theorem allMapa14 : InsideAt 254 allMapr14 :=
  InsideAt.right (d:=parcels13) (e:=allMapr14) allMapa13 (by decide +kernel)
theorem package254 : InsideAt 254 parcels14 := InsideAt.left (d:=parcels14) (e:=allMapr15) allMapa14
theorem allMapa15 : InsideAt 355 allMapr15 :=
  InsideAt.right (d:=parcels14) (e:=allMapr15) allMapa14 (by decide +kernel)
theorem package355 : InsideAt 355 parcels15 := InsideAt.left (d:=parcels15) (e:=allMapr16) allMapa15
theorem allMapa16 : InsideAt 404 allMapr16 :=
  InsideAt.right (d:=parcels15) (e:=allMapr16) allMapa15 (by decide +kernel)
theorem package404 : InsideAt 404 parcels16 := InsideAt.left (d:=parcels16) (e:=allMapr17) allMapa16
theorem allMapa17 : InsideAt 408 allMapr17 :=
  InsideAt.right (d:=parcels16) (e:=allMapr17) allMapa16 (by decide +kernel)
theorem package408 : InsideAt 408 parcels17 := InsideAt.left (d:=parcels17) (e:=allMapr18) allMapa17
theorem allMapa18 : InsideAt 409 allMapr18 :=
  InsideAt.right (d:=parcels17) (e:=allMapr18) allMapa17 (by decide +kernel)
theorem package409 : InsideAt 409 parcels18 := InsideAt.left (d:=parcels18) (e:=allMapr19) allMapa18
theorem allMapa19 : InsideAt 520 allMapr19 :=
  InsideAt.right (d:=parcels18) (e:=allMapr19) allMapa18 (by decide +kernel)
theorem package520 : InsideAt 520 parcels19 := InsideAt.left (d:=parcels19) (e:=allMapr20) allMapa19
theorem allMapa20 : InsideAt 943 allMapr20 :=
  InsideAt.right (d:=parcels19) (e:=allMapr20) allMapa19 (by decide +kernel)
theorem package943 : InsideAt 943 parcels20 := InsideAt.left (d:=parcels20) (e:=allMapr21) allMapa20
theorem allMapa21 : InsideAt 1576 allMapr21 :=
  InsideAt.right (d:=parcels20) (e:=allMapr21) allMapa20 (by decide +kernel)
theorem package1576 : InsideAt 1576 parcels21 := InsideAt.left (d:=parcels21) (e:=allMapr22) allMapa21
theorem allMapa22 : InsideAt 1863 allMapr22 :=
  InsideAt.right (d:=parcels21) (e:=allMapr22) allMapa21 (by decide +kernel)
theorem package1863 : InsideAt 1863 parcels22 := InsideAt.left (d:=parcels22) (e:=allMapr23) allMapa22
theorem allMapa23 : InsideAt 1960 allMapr23 :=
  InsideAt.right (d:=parcels22) (e:=allMapr23) allMapa22 (by decide +kernel)
theorem package1960 : InsideAt 1960 parcels23 := InsideAt.left (d:=parcels23) (e:=allMapr24) allMapa23
theorem allMapa24 : InsideAt 1988 allMapr24 :=
  InsideAt.right (d:=parcels23) (e:=allMapr24) allMapa23 (by decide +kernel)
theorem package1988 : InsideAt 1988 parcels24 := InsideAt.left (d:=parcels24) (e:=allMapr25) allMapa24
theorem allMapa25 : InsideAt 1993 allMapr25 :=
  InsideAt.right (d:=parcels24) (e:=allMapr25) allMapa24 (by decide +kernel)
theorem package1993 : InsideAt 1993 parcels25 := InsideAt.left (d:=parcels25) (e:=allMapr26) allMapa25
theorem allMapa26 : InsideAt 1994 allMapr26 :=
  InsideAt.right (d:=parcels25) (e:=allMapr26) allMapa25 (by decide +kernel)
theorem package1994 : InsideAt 1994 parcels26 := InsideAt.left (d:=parcels26) (e:=allMapr27) allMapa26
theorem allMapa27 : InsideAt 1995 allMapr27 :=
  InsideAt.right (d:=parcels26) (e:=allMapr27) allMapa26 (by decide +kernel)
theorem package1995 : InsideAt 1995 parcels27 := InsideAt.left (d:=parcels27) (e:=allMapr28) allMapa27
theorem allMapa28 : InsideAt 3148 allMapr28 :=
  InsideAt.right (d:=parcels27) (e:=allMapr28) allMapa27 (by decide +kernel)
theorem package3148 : InsideAt 3148 parcels28 := InsideAt.left (d:=parcels28) (e:=allMapr29) allMapa28
theorem allMapa29 : InsideAt 4791 allMapr29 :=
  InsideAt.right (d:=parcels28) (e:=allMapr29) allMapa28 (by decide +kernel)
theorem package4791 : InsideAt 4791 parcels29 := InsideAt.left (d:=parcels29) (e:=allMapr30) allMapa29
theorem allMapa30 : InsideAt 5013 allMapr30 :=
  InsideAt.right (d:=parcels29) (e:=allMapr30) allMapa29 (by decide +kernel)
theorem package5013 : InsideAt 5013 parcels30 := InsideAt.left (d:=parcels30) (e:=allMapr31) allMapa30
theorem allMapa31 : InsideAt 5203 allMapr31 :=
  InsideAt.right (d:=parcels30) (e:=allMapr31) allMapa30 (by decide +kernel)
theorem package5203 : InsideAt 5203 parcels31 := InsideAt.left (d:=parcels31) (e:=allMapr32) allMapa31
theorem allMapa32 : InsideAt 5568 allMapr32 :=
  InsideAt.right (d:=parcels31) (e:=allMapr32) allMapa31 (by decide +kernel)
theorem package5568 : InsideAt 5568 parcels32 := InsideAt.left (d:=parcels32) (e:=allMapr33) allMapa32
theorem allMapa33 : InsideAt 5915 allMapr33 :=
  InsideAt.right (d:=parcels32) (e:=allMapr33) allMapa32 (by decide +kernel)
theorem package5915 : InsideAt 5915 parcels33 := InsideAt.left (d:=parcels33) (e:=allMapr34) allMapa33
theorem allMapa34 : InsideAt 6060 allMapr34 :=
  InsideAt.right (d:=parcels33) (e:=allMapr34) allMapa33 (by decide +kernel)
theorem package6060 : InsideAt 6060 parcels34 := InsideAt.left (d:=parcels34) (e:=allMapr35) allMapa34
theorem allMapa35 : InsideAt 6117 allMapr35 :=
  InsideAt.right (d:=parcels34) (e:=allMapr35) allMapa34 (by decide +kernel)
theorem package6117 : InsideAt 6117 parcels35 := InsideAt.left (d:=parcels35) (e:=allMapr36) allMapa35
theorem allMapa36 : InsideAt 6139 allMapr36 :=
  InsideAt.right (d:=parcels35) (e:=allMapr36) allMapa35 (by decide +kernel)
theorem package6139 : InsideAt 6139 parcels36 := InsideAt.left (d:=parcels36) (e:=allMapr37) allMapa36
theorem allMapa37 : InsideAt 6141 allMapr37 :=
  InsideAt.right (d:=parcels36) (e:=allMapr37) allMapa36 (by decide +kernel)
theorem package6141 : InsideAt 6141 parcels37 := allMapa37
def slice0xr0 : Delivery := part0z0
theorem slice0xa0 : InsideAt 0 slice0xr0 := by
  have h := package0
  exact h
theorem page0 : InsideAt 0 part0z0 := slice0xa0
def slice1xr0 : Delivery := part1z0
theorem slice1xa0 : InsideAt 1 slice1xr0 := by
  have h := package1
  exact h
theorem page1 : InsideAt 1 part1z0 := slice1xa0
def slice2xr0 : Delivery := part2z0
theorem slice2xa0 : InsideAt 2 slice2xr0 := by
  have h := package2
  exact h
theorem page2 : InsideAt 2 part2z0 := slice2xa0
def slice3xr0 : Delivery := part3z0
theorem slice3xa0 : InsideAt 3 slice3xr0 := by
  have h := package3
  exact h
theorem page3 : InsideAt 3 part3z0 := slice3xa0
def slice4xr0 : Delivery := part4z0
theorem slice4xa0 : InsideAt 4 slice4xr0 := by
  have h := package4
  exact h
theorem page4 : InsideAt 4 part4z0 := slice4xa0
def slice5xr0 : Delivery := part5z0
theorem slice5xa0 : InsideAt 6 slice5xr0 := by
  have h := package6
  exact h
theorem page6 : InsideAt 6 part5z0 := slice5xa0
def slice6xr0 : Delivery := part6z0
theorem slice6xa0 : InsideAt 8 slice6xr0 := by
  have h := package8
  exact h
theorem page8 : InsideAt 8 part6z0 := slice6xa0
def slice7xr0 : Delivery := part7z0
theorem slice7xa0 : InsideAt 10 slice7xr0 := by
  have h := package10
  exact h
theorem page10 : InsideAt 10 part7z0 := slice7xa0
def slice8xr0 : Delivery := part8z0
theorem slice8xa0 : InsideAt 12 slice8xr0 := by
  have h := package12
  exact h
theorem page12 : InsideAt 12 part8z0 := slice8xa0
def slice9xr1 : Delivery := part9z28
def slice9xr0 : Delivery := part9z0 ++ slice9xr1
theorem slice9xa0 : InsideAt 13 slice9xr0 := by
  have h := package13
  exact h
theorem page13 : InsideAt 13 part9z0 := InsideAt.left (d:=part9z0) (e:=slice9xr1) slice9xa0
theorem slice9xa1 : InsideAt 41 slice9xr1 :=
  InsideAt.right (d:=part9z0) (e:=slice9xr1) slice9xa0 (by decide +kernel)
theorem page41 : InsideAt 41 part9z28 := slice9xa1
def slice10xr1 : Delivery := part10z28
def slice10xr0 : Delivery := part10z0 ++ slice10xr1
theorem slice10xa0 : InsideAt 46 slice10xr0 := by
  have h := package46
  exact h
theorem page46 : InsideAt 46 part10z0 := InsideAt.left (d:=part10z0) (e:=slice10xr1) slice10xa0
theorem slice10xa1 : InsideAt 74 slice10xr1 :=
  InsideAt.right (d:=part10z0) (e:=slice10xr1) slice10xa0 (by decide +kernel)
theorem page74 : InsideAt 74 part10z28 := slice10xa1
def slice11xr1 : Delivery := part11z28
def slice11xr0 : Delivery := part11z0 ++ slice11xr1
theorem slice11xa0 : InsideAt 76 slice11xr0 := by
  have h := package76
  exact h
theorem page76 : InsideAt 76 part11z0 := InsideAt.left (d:=part11z0) (e:=slice11xr1) slice11xa0
theorem slice11xa1 : InsideAt 104 slice11xr1 :=
  InsideAt.right (d:=part11z0) (e:=slice11xr1) slice11xa0 (by decide +kernel)
theorem page104 : InsideAt 104 part11z28 := slice11xa1
def slice12xr2 : Delivery := part12z56
def slice12xr1 : Delivery := part12z28 ++ slice12xr2
def slice12xr0 : Delivery := part12z0 ++ slice12xr1
theorem slice12xa0 : InsideAt 110 slice12xr0 := by
  have h := package110
  simp only [parcels12,List.append_assoc] at h
  exact h
theorem page110 : InsideAt 110 part12z0 := InsideAt.left (d:=part12z0) (e:=slice12xr1) slice12xa0
theorem slice12xa1 : InsideAt 138 slice12xr1 :=
  InsideAt.right (d:=part12z0) (e:=slice12xr1) slice12xa0 (by decide +kernel)
theorem page138 : InsideAt 138 part12z28 := InsideAt.left (d:=part12z28) (e:=slice12xr2) slice12xa1
theorem slice12xa2 : InsideAt 166 slice12xr2 :=
  InsideAt.right (d:=part12z28) (e:=slice12xr2) slice12xa1 (by decide +kernel)
theorem page166 : InsideAt 166 part12z56 := slice12xa2
def slice13xr2 : Delivery := part13z56
def slice13xr1 : Delivery := part13z28 ++ slice13xr2
def slice13xr0 : Delivery := part13z0 ++ slice13xr1
theorem slice13xa0 : InsideAt 170 slice13xr0 := by
  have h := package170
  simp only [parcels13,List.append_assoc] at h
  exact h
theorem page170 : InsideAt 170 part13z0 := InsideAt.left (d:=part13z0) (e:=slice13xr1) slice13xa0
theorem slice13xa1 : InsideAt 198 slice13xr1 :=
  InsideAt.right (d:=part13z0) (e:=slice13xr1) slice13xa0 (by decide +kernel)
theorem page198 : InsideAt 198 part13z28 := InsideAt.left (d:=part13z28) (e:=slice13xr2) slice13xa1
theorem slice13xa2 : InsideAt 226 slice13xr2 :=
  InsideAt.right (d:=part13z28) (e:=slice13xr2) slice13xa1 (by decide +kernel)
theorem page226 : InsideAt 226 part13z56 := slice13xa2
def slice14xr3 : Delivery := part14z84
def slice14xr2 : Delivery := part14z56 ++ slice14xr3
def slice14xr1 : Delivery := part14z28 ++ slice14xr2
def slice14xr0 : Delivery := part14z0 ++ slice14xr1
theorem slice14xa0 : InsideAt 254 slice14xr0 := by
  have h := package254
  simp only [parcels14,List.append_assoc] at h
  exact h
theorem page254 : InsideAt 254 part14z0 := InsideAt.left (d:=part14z0) (e:=slice14xr1) slice14xa0
theorem slice14xa1 : InsideAt 282 slice14xr1 :=
  InsideAt.right (d:=part14z0) (e:=slice14xr1) slice14xa0 (by decide +kernel)
theorem page282 : InsideAt 282 part14z28 := InsideAt.left (d:=part14z28) (e:=slice14xr2) slice14xa1
theorem slice14xa2 : InsideAt 310 slice14xr2 :=
  InsideAt.right (d:=part14z28) (e:=slice14xr2) slice14xa1 (by decide +kernel)
theorem page310 : InsideAt 310 part14z56 := InsideAt.left (d:=part14z56) (e:=slice14xr3) slice14xa2
theorem slice14xa3 : InsideAt 338 slice14xr3 :=
  InsideAt.right (d:=part14z56) (e:=slice14xr3) slice14xa2 (by decide +kernel)
theorem page338 : InsideAt 338 part14z84 := slice14xa3
def slice15xr1 : Delivery := part15z28
def slice15xr0 : Delivery := part15z0 ++ slice15xr1
theorem slice15xa0 : InsideAt 355 slice15xr0 := by
  have h := package355
  exact h
theorem page355 : InsideAt 355 part15z0 := InsideAt.left (d:=part15z0) (e:=slice15xr1) slice15xa0
theorem slice15xa1 : InsideAt 383 slice15xr1 :=
  InsideAt.right (d:=part15z0) (e:=slice15xr1) slice15xa0 (by decide +kernel)
theorem page383 : InsideAt 383 part15z28 := slice15xa1
def slice16xr0 : Delivery := part16z0
theorem slice16xa0 : InsideAt 404 slice16xr0 := by
  have h := package404
  exact h
theorem page404 : InsideAt 404 part16z0 := slice16xa0
def slice17xr0 : Delivery := part17z0
theorem slice17xa0 : InsideAt 408 slice17xr0 := by
  have h := package408
  exact h
theorem page408 : InsideAt 408 part17z0 := slice17xa0
def slice18xr3 : Delivery := part18z84
def slice18xr2 : Delivery := part18z56 ++ slice18xr3
def slice18xr1 : Delivery := part18z28 ++ slice18xr2
def slice18xr0 : Delivery := part18z0 ++ slice18xr1
theorem slice18xa0 : InsideAt 409 slice18xr0 := by
  have h := package409
  simp only [parcels18,List.append_assoc] at h
  exact h
theorem page409 : InsideAt 409 part18z0 := InsideAt.left (d:=part18z0) (e:=slice18xr1) slice18xa0
theorem slice18xa1 : InsideAt 437 slice18xr1 :=
  InsideAt.right (d:=part18z0) (e:=slice18xr1) slice18xa0 (by decide +kernel)
theorem page437 : InsideAt 437 part18z28 := InsideAt.left (d:=part18z28) (e:=slice18xr2) slice18xa1
theorem slice18xa2 : InsideAt 465 slice18xr2 :=
  InsideAt.right (d:=part18z28) (e:=slice18xr2) slice18xa1 (by decide +kernel)
theorem page465 : InsideAt 465 part18z56 := InsideAt.left (d:=part18z56) (e:=slice18xr3) slice18xa2
theorem slice18xa3 : InsideAt 493 slice18xr3 :=
  InsideAt.right (d:=part18z56) (e:=slice18xr3) slice18xa2 (by decide +kernel)
theorem page493 : InsideAt 493 part18z84 := slice18xa3
def slice19xr15 : Delivery := part19z420
def slice19xr14 : Delivery := part19z392 ++ slice19xr15
def slice19xr13 : Delivery := part19z364 ++ slice19xr14
def slice19xr12 : Delivery := part19z336 ++ slice19xr13
def slice19xr11 : Delivery := part19z308 ++ slice19xr12
def slice19xr10 : Delivery := part19z280 ++ slice19xr11
def slice19xr9 : Delivery := part19z252 ++ slice19xr10
def slice19xr8 : Delivery := part19z224 ++ slice19xr9
def slice19xr7 : Delivery := part19z196 ++ slice19xr8
def slice19xr6 : Delivery := part19z168 ++ slice19xr7
def slice19xr5 : Delivery := part19z140 ++ slice19xr6
def slice19xr4 : Delivery := part19z112 ++ slice19xr5
def slice19xr3 : Delivery := part19z84 ++ slice19xr4
def slice19xr2 : Delivery := part19z56 ++ slice19xr3
def slice19xr1 : Delivery := part19z28 ++ slice19xr2
def slice19xr0 : Delivery := part19z0 ++ slice19xr1
theorem slice19xa0 : InsideAt 520 slice19xr0 := by
  have h := package520
  simp only [parcels19,List.append_assoc] at h
  exact h
theorem page520 : InsideAt 520 part19z0 := InsideAt.left (d:=part19z0) (e:=slice19xr1) slice19xa0
theorem slice19xa1 : InsideAt 548 slice19xr1 :=
  InsideAt.right (d:=part19z0) (e:=slice19xr1) slice19xa0 (by decide +kernel)
theorem page548 : InsideAt 548 part19z28 := InsideAt.left (d:=part19z28) (e:=slice19xr2) slice19xa1
theorem slice19xa2 : InsideAt 576 slice19xr2 :=
  InsideAt.right (d:=part19z28) (e:=slice19xr2) slice19xa1 (by decide +kernel)
theorem page576 : InsideAt 576 part19z56 := InsideAt.left (d:=part19z56) (e:=slice19xr3) slice19xa2
theorem slice19xa3 : InsideAt 604 slice19xr3 :=
  InsideAt.right (d:=part19z56) (e:=slice19xr3) slice19xa2 (by decide +kernel)
theorem page604 : InsideAt 604 part19z84 := InsideAt.left (d:=part19z84) (e:=slice19xr4) slice19xa3
theorem slice19xa4 : InsideAt 632 slice19xr4 :=
  InsideAt.right (d:=part19z84) (e:=slice19xr4) slice19xa3 (by decide +kernel)
theorem page632 : InsideAt 632 part19z112 := InsideAt.left (d:=part19z112) (e:=slice19xr5) slice19xa4
theorem slice19xa5 : InsideAt 660 slice19xr5 :=
  InsideAt.right (d:=part19z112) (e:=slice19xr5) slice19xa4 (by decide +kernel)
theorem page660 : InsideAt 660 part19z140 := InsideAt.left (d:=part19z140) (e:=slice19xr6) slice19xa5
theorem slice19xa6 : InsideAt 688 slice19xr6 :=
  InsideAt.right (d:=part19z140) (e:=slice19xr6) slice19xa5 (by decide +kernel)
theorem page688 : InsideAt 688 part19z168 := InsideAt.left (d:=part19z168) (e:=slice19xr7) slice19xa6
theorem slice19xa7 : InsideAt 716 slice19xr7 :=
  InsideAt.right (d:=part19z168) (e:=slice19xr7) slice19xa6 (by decide +kernel)
theorem page716 : InsideAt 716 part19z196 := InsideAt.left (d:=part19z196) (e:=slice19xr8) slice19xa7
theorem slice19xa8 : InsideAt 744 slice19xr8 :=
  InsideAt.right (d:=part19z196) (e:=slice19xr8) slice19xa7 (by decide +kernel)
theorem page744 : InsideAt 744 part19z224 := InsideAt.left (d:=part19z224) (e:=slice19xr9) slice19xa8
theorem slice19xa9 : InsideAt 772 slice19xr9 :=
  InsideAt.right (d:=part19z224) (e:=slice19xr9) slice19xa8 (by decide +kernel)
theorem page772 : InsideAt 772 part19z252 := InsideAt.left (d:=part19z252) (e:=slice19xr10) slice19xa9
theorem slice19xa10 : InsideAt 800 slice19xr10 :=
  InsideAt.right (d:=part19z252) (e:=slice19xr10) slice19xa9 (by decide +kernel)
theorem page800 : InsideAt 800 part19z280 := InsideAt.left (d:=part19z280) (e:=slice19xr11) slice19xa10
theorem slice19xa11 : InsideAt 828 slice19xr11 :=
  InsideAt.right (d:=part19z280) (e:=slice19xr11) slice19xa10 (by decide +kernel)
theorem page828 : InsideAt 828 part19z308 := InsideAt.left (d:=part19z308) (e:=slice19xr12) slice19xa11
theorem slice19xa12 : InsideAt 856 slice19xr12 :=
  InsideAt.right (d:=part19z308) (e:=slice19xr12) slice19xa11 (by decide +kernel)
theorem page856 : InsideAt 856 part19z336 := InsideAt.left (d:=part19z336) (e:=slice19xr13) slice19xa12
theorem slice19xa13 : InsideAt 884 slice19xr13 :=
  InsideAt.right (d:=part19z336) (e:=slice19xr13) slice19xa12 (by decide +kernel)
theorem page884 : InsideAt 884 part19z364 := InsideAt.left (d:=part19z364) (e:=slice19xr14) slice19xa13
theorem slice19xa14 : InsideAt 912 slice19xr14 :=
  InsideAt.right (d:=part19z364) (e:=slice19xr14) slice19xa13 (by decide +kernel)
theorem page912 : InsideAt 912 part19z392 := InsideAt.left (d:=part19z392) (e:=slice19xr15) slice19xa14
theorem slice19xa15 : InsideAt 940 slice19xr15 :=
  InsideAt.right (d:=part19z392) (e:=slice19xr15) slice19xa14 (by decide +kernel)
theorem page940 : InsideAt 940 part19z420 := slice19xa15
def slice20xr22 : Delivery := part20z616
def slice20xr21 : Delivery := part20z588 ++ slice20xr22
def slice20xr20 : Delivery := part20z560 ++ slice20xr21
def slice20xr19 : Delivery := part20z532 ++ slice20xr20
def slice20xr18 : Delivery := part20z504 ++ slice20xr19
def slice20xr17 : Delivery := part20z476 ++ slice20xr18
def slice20xr16 : Delivery := part20z448 ++ slice20xr17
def slice20xr15 : Delivery := part20z420 ++ slice20xr16
def slice20xr14 : Delivery := part20z392 ++ slice20xr15
def slice20xr13 : Delivery := part20z364 ++ slice20xr14
def slice20xr12 : Delivery := part20z336 ++ slice20xr13
def slice20xr11 : Delivery := part20z308 ++ slice20xr12
def slice20xr10 : Delivery := part20z280 ++ slice20xr11
def slice20xr9 : Delivery := part20z252 ++ slice20xr10
def slice20xr8 : Delivery := part20z224 ++ slice20xr9
def slice20xr7 : Delivery := part20z196 ++ slice20xr8
def slice20xr6 : Delivery := part20z168 ++ slice20xr7
def slice20xr5 : Delivery := part20z140 ++ slice20xr6
def slice20xr4 : Delivery := part20z112 ++ slice20xr5
def slice20xr3 : Delivery := part20z84 ++ slice20xr4
def slice20xr2 : Delivery := part20z56 ++ slice20xr3
def slice20xr1 : Delivery := part20z28 ++ slice20xr2
def slice20xr0 : Delivery := part20z0 ++ slice20xr1
theorem slice20xa0 : InsideAt 943 slice20xr0 := by
  have h := package943
  simp only [parcels20,List.append_assoc] at h
  exact h
theorem page943 : InsideAt 943 part20z0 := InsideAt.left (d:=part20z0) (e:=slice20xr1) slice20xa0
theorem slice20xa1 : InsideAt 971 slice20xr1 :=
  InsideAt.right (d:=part20z0) (e:=slice20xr1) slice20xa0 (by decide +kernel)
theorem page971 : InsideAt 971 part20z28 := InsideAt.left (d:=part20z28) (e:=slice20xr2) slice20xa1
theorem slice20xa2 : InsideAt 999 slice20xr2 :=
  InsideAt.right (d:=part20z28) (e:=slice20xr2) slice20xa1 (by decide +kernel)
theorem page999 : InsideAt 999 part20z56 := InsideAt.left (d:=part20z56) (e:=slice20xr3) slice20xa2
theorem slice20xa3 : InsideAt 1027 slice20xr3 :=
  InsideAt.right (d:=part20z56) (e:=slice20xr3) slice20xa2 (by decide +kernel)
theorem page1027 : InsideAt 1027 part20z84 := InsideAt.left (d:=part20z84) (e:=slice20xr4) slice20xa3
theorem slice20xa4 : InsideAt 1055 slice20xr4 :=
  InsideAt.right (d:=part20z84) (e:=slice20xr4) slice20xa3 (by decide +kernel)
theorem page1055 : InsideAt 1055 part20z112 := InsideAt.left (d:=part20z112) (e:=slice20xr5) slice20xa4
theorem slice20xa5 : InsideAt 1083 slice20xr5 :=
  InsideAt.right (d:=part20z112) (e:=slice20xr5) slice20xa4 (by decide +kernel)
theorem page1083 : InsideAt 1083 part20z140 := InsideAt.left (d:=part20z140) (e:=slice20xr6) slice20xa5
theorem slice20xa6 : InsideAt 1111 slice20xr6 :=
  InsideAt.right (d:=part20z140) (e:=slice20xr6) slice20xa5 (by decide +kernel)
theorem page1111 : InsideAt 1111 part20z168 := InsideAt.left (d:=part20z168) (e:=slice20xr7) slice20xa6
theorem slice20xa7 : InsideAt 1139 slice20xr7 :=
  InsideAt.right (d:=part20z168) (e:=slice20xr7) slice20xa6 (by decide +kernel)
theorem page1139 : InsideAt 1139 part20z196 := InsideAt.left (d:=part20z196) (e:=slice20xr8) slice20xa7
theorem slice20xa8 : InsideAt 1167 slice20xr8 :=
  InsideAt.right (d:=part20z196) (e:=slice20xr8) slice20xa7 (by decide +kernel)
theorem page1167 : InsideAt 1167 part20z224 := InsideAt.left (d:=part20z224) (e:=slice20xr9) slice20xa8
theorem slice20xa9 : InsideAt 1195 slice20xr9 :=
  InsideAt.right (d:=part20z224) (e:=slice20xr9) slice20xa8 (by decide +kernel)
theorem page1195 : InsideAt 1195 part20z252 := InsideAt.left (d:=part20z252) (e:=slice20xr10) slice20xa9
theorem slice20xa10 : InsideAt 1223 slice20xr10 :=
  InsideAt.right (d:=part20z252) (e:=slice20xr10) slice20xa9 (by decide +kernel)
theorem page1223 : InsideAt 1223 part20z280 := InsideAt.left (d:=part20z280) (e:=slice20xr11) slice20xa10
theorem slice20xa11 : InsideAt 1251 slice20xr11 :=
  InsideAt.right (d:=part20z280) (e:=slice20xr11) slice20xa10 (by decide +kernel)
theorem page1251 : InsideAt 1251 part20z308 := InsideAt.left (d:=part20z308) (e:=slice20xr12) slice20xa11
theorem slice20xa12 : InsideAt 1279 slice20xr12 :=
  InsideAt.right (d:=part20z308) (e:=slice20xr12) slice20xa11 (by decide +kernel)
theorem page1279 : InsideAt 1279 part20z336 := InsideAt.left (d:=part20z336) (e:=slice20xr13) slice20xa12
theorem slice20xa13 : InsideAt 1307 slice20xr13 :=
  InsideAt.right (d:=part20z336) (e:=slice20xr13) slice20xa12 (by decide +kernel)
theorem page1307 : InsideAt 1307 part20z364 := InsideAt.left (d:=part20z364) (e:=slice20xr14) slice20xa13
theorem slice20xa14 : InsideAt 1335 slice20xr14 :=
  InsideAt.right (d:=part20z364) (e:=slice20xr14) slice20xa13 (by decide +kernel)
theorem page1335 : InsideAt 1335 part20z392 := InsideAt.left (d:=part20z392) (e:=slice20xr15) slice20xa14
theorem slice20xa15 : InsideAt 1363 slice20xr15 :=
  InsideAt.right (d:=part20z392) (e:=slice20xr15) slice20xa14 (by decide +kernel)
theorem page1363 : InsideAt 1363 part20z420 := InsideAt.left (d:=part20z420) (e:=slice20xr16) slice20xa15
theorem slice20xa16 : InsideAt 1391 slice20xr16 :=
  InsideAt.right (d:=part20z420) (e:=slice20xr16) slice20xa15 (by decide +kernel)
theorem page1391 : InsideAt 1391 part20z448 := InsideAt.left (d:=part20z448) (e:=slice20xr17) slice20xa16
theorem slice20xa17 : InsideAt 1419 slice20xr17 :=
  InsideAt.right (d:=part20z448) (e:=slice20xr17) slice20xa16 (by decide +kernel)
theorem page1419 : InsideAt 1419 part20z476 := InsideAt.left (d:=part20z476) (e:=slice20xr18) slice20xa17
theorem slice20xa18 : InsideAt 1447 slice20xr18 :=
  InsideAt.right (d:=part20z476) (e:=slice20xr18) slice20xa17 (by decide +kernel)
theorem page1447 : InsideAt 1447 part20z504 := InsideAt.left (d:=part20z504) (e:=slice20xr19) slice20xa18
theorem slice20xa19 : InsideAt 1475 slice20xr19 :=
  InsideAt.right (d:=part20z504) (e:=slice20xr19) slice20xa18 (by decide +kernel)
theorem page1475 : InsideAt 1475 part20z532 := InsideAt.left (d:=part20z532) (e:=slice20xr20) slice20xa19
theorem slice20xa20 : InsideAt 1503 slice20xr20 :=
  InsideAt.right (d:=part20z532) (e:=slice20xr20) slice20xa19 (by decide +kernel)
theorem page1503 : InsideAt 1503 part20z560 := InsideAt.left (d:=part20z560) (e:=slice20xr21) slice20xa20
theorem slice20xa21 : InsideAt 1531 slice20xr21 :=
  InsideAt.right (d:=part20z560) (e:=slice20xr21) slice20xa20 (by decide +kernel)
theorem page1531 : InsideAt 1531 part20z588 := InsideAt.left (d:=part20z588) (e:=slice20xr22) slice20xa21
theorem slice20xa22 : InsideAt 1559 slice20xr22 :=
  InsideAt.right (d:=part20z588) (e:=slice20xr22) slice20xa21 (by decide +kernel)
theorem page1559 : InsideAt 1559 part20z616 := slice20xa22
def slice21xr10 : Delivery := part21z280
def slice21xr9 : Delivery := part21z252 ++ slice21xr10
def slice21xr8 : Delivery := part21z224 ++ slice21xr9
def slice21xr7 : Delivery := part21z196 ++ slice21xr8
def slice21xr6 : Delivery := part21z168 ++ slice21xr7
def slice21xr5 : Delivery := part21z140 ++ slice21xr6
def slice21xr4 : Delivery := part21z112 ++ slice21xr5
def slice21xr3 : Delivery := part21z84 ++ slice21xr4
def slice21xr2 : Delivery := part21z56 ++ slice21xr3
def slice21xr1 : Delivery := part21z28 ++ slice21xr2
def slice21xr0 : Delivery := part21z0 ++ slice21xr1
theorem slice21xa0 : InsideAt 1576 slice21xr0 := by
  have h := package1576
  simp only [parcels21,List.append_assoc] at h
  exact h
theorem page1576 : InsideAt 1576 part21z0 := InsideAt.left (d:=part21z0) (e:=slice21xr1) slice21xa0
theorem slice21xa1 : InsideAt 1604 slice21xr1 :=
  InsideAt.right (d:=part21z0) (e:=slice21xr1) slice21xa0 (by decide +kernel)
theorem page1604 : InsideAt 1604 part21z28 := InsideAt.left (d:=part21z28) (e:=slice21xr2) slice21xa1
theorem slice21xa2 : InsideAt 1632 slice21xr2 :=
  InsideAt.right (d:=part21z28) (e:=slice21xr2) slice21xa1 (by decide +kernel)
theorem page1632 : InsideAt 1632 part21z56 := InsideAt.left (d:=part21z56) (e:=slice21xr3) slice21xa2
theorem slice21xa3 : InsideAt 1660 slice21xr3 :=
  InsideAt.right (d:=part21z56) (e:=slice21xr3) slice21xa2 (by decide +kernel)
theorem page1660 : InsideAt 1660 part21z84 := InsideAt.left (d:=part21z84) (e:=slice21xr4) slice21xa3
theorem slice21xa4 : InsideAt 1688 slice21xr4 :=
  InsideAt.right (d:=part21z84) (e:=slice21xr4) slice21xa3 (by decide +kernel)
theorem page1688 : InsideAt 1688 part21z112 := InsideAt.left (d:=part21z112) (e:=slice21xr5) slice21xa4
theorem slice21xa5 : InsideAt 1716 slice21xr5 :=
  InsideAt.right (d:=part21z112) (e:=slice21xr5) slice21xa4 (by decide +kernel)
theorem page1716 : InsideAt 1716 part21z140 := InsideAt.left (d:=part21z140) (e:=slice21xr6) slice21xa5
theorem slice21xa6 : InsideAt 1744 slice21xr6 :=
  InsideAt.right (d:=part21z140) (e:=slice21xr6) slice21xa5 (by decide +kernel)
theorem page1744 : InsideAt 1744 part21z168 := InsideAt.left (d:=part21z168) (e:=slice21xr7) slice21xa6
theorem slice21xa7 : InsideAt 1772 slice21xr7 :=
  InsideAt.right (d:=part21z168) (e:=slice21xr7) slice21xa6 (by decide +kernel)
theorem page1772 : InsideAt 1772 part21z196 := InsideAt.left (d:=part21z196) (e:=slice21xr8) slice21xa7
theorem slice21xa8 : InsideAt 1800 slice21xr8 :=
  InsideAt.right (d:=part21z196) (e:=slice21xr8) slice21xa7 (by decide +kernel)
theorem page1800 : InsideAt 1800 part21z224 := InsideAt.left (d:=part21z224) (e:=slice21xr9) slice21xa8
theorem slice21xa9 : InsideAt 1828 slice21xr9 :=
  InsideAt.right (d:=part21z224) (e:=slice21xr9) slice21xa8 (by decide +kernel)
theorem page1828 : InsideAt 1828 part21z252 := InsideAt.left (d:=part21z252) (e:=slice21xr10) slice21xa9
theorem slice21xa10 : InsideAt 1856 slice21xr10 :=
  InsideAt.right (d:=part21z252) (e:=slice21xr10) slice21xa9 (by decide +kernel)
theorem page1856 : InsideAt 1856 part21z280 := slice21xa10
def slice22xr3 : Delivery := part22z84
def slice22xr2 : Delivery := part22z56 ++ slice22xr3
def slice22xr1 : Delivery := part22z28 ++ slice22xr2
def slice22xr0 : Delivery := part22z0 ++ slice22xr1
theorem slice22xa0 : InsideAt 1863 slice22xr0 := by
  have h := package1863
  simp only [parcels22,List.append_assoc] at h
  exact h
theorem page1863 : InsideAt 1863 part22z0 := InsideAt.left (d:=part22z0) (e:=slice22xr1) slice22xa0
theorem slice22xa1 : InsideAt 1891 slice22xr1 :=
  InsideAt.right (d:=part22z0) (e:=slice22xr1) slice22xa0 (by decide +kernel)
theorem page1891 : InsideAt 1891 part22z28 := InsideAt.left (d:=part22z28) (e:=slice22xr2) slice22xa1
theorem slice22xa2 : InsideAt 1919 slice22xr2 :=
  InsideAt.right (d:=part22z28) (e:=slice22xr2) slice22xa1 (by decide +kernel)
theorem page1919 : InsideAt 1919 part22z56 := InsideAt.left (d:=part22z56) (e:=slice22xr3) slice22xa2
theorem slice22xa3 : InsideAt 1947 slice22xr3 :=
  InsideAt.right (d:=part22z56) (e:=slice22xr3) slice22xa2 (by decide +kernel)
theorem page1947 : InsideAt 1947 part22z84 := slice22xa3
def slice23xr0 : Delivery := part23z0
theorem slice23xa0 : InsideAt 1960 slice23xr0 := by
  have h := package1960
  exact h
theorem page1960 : InsideAt 1960 part23z0 := slice23xa0
def slice24xr0 : Delivery := part24z0
theorem slice24xa0 : InsideAt 1988 slice24xr0 := by
  have h := package1988
  exact h
theorem page1988 : InsideAt 1988 part24z0 := slice24xa0
def slice25xr0 : Delivery := part25z0
theorem slice25xa0 : InsideAt 1993 slice25xr0 := by
  have h := package1993
  exact h
theorem page1993 : InsideAt 1993 part25z0 := slice25xa0
def slice26xr0 : Delivery := part26z0
theorem slice26xa0 : InsideAt 1994 slice26xr0 := by
  have h := package1994
  exact h
theorem page1994 : InsideAt 1994 part26z0 := slice26xa0
def slice27xr41 : Delivery := part27z1148
def slice27xr40 : Delivery := part27z1120 ++ slice27xr41
def slice27xr39 : Delivery := part27z1092 ++ slice27xr40
def slice27xr38 : Delivery := part27z1064 ++ slice27xr39
def slice27xr37 : Delivery := part27z1036 ++ slice27xr38
def slice27xr36 : Delivery := part27z1008 ++ slice27xr37
def slice27xr35 : Delivery := part27z980 ++ slice27xr36
def slice27xr34 : Delivery := part27z952 ++ slice27xr35
def slice27xr33 : Delivery := part27z924 ++ slice27xr34
def slice27xr32 : Delivery := part27z896 ++ slice27xr33
def slice27xr31 : Delivery := part27z868 ++ slice27xr32
def slice27xr30 : Delivery := part27z840 ++ slice27xr31
def slice27xr29 : Delivery := part27z812 ++ slice27xr30
def slice27xr28 : Delivery := part27z784 ++ slice27xr29
def slice27xr27 : Delivery := part27z756 ++ slice27xr28
def slice27xr26 : Delivery := part27z728 ++ slice27xr27
def slice27xr25 : Delivery := part27z700 ++ slice27xr26
def slice27xr24 : Delivery := part27z672 ++ slice27xr25
def slice27xr23 : Delivery := part27z644 ++ slice27xr24
def slice27xr22 : Delivery := part27z616 ++ slice27xr23
def slice27xr21 : Delivery := part27z588 ++ slice27xr22
def slice27xr20 : Delivery := part27z560 ++ slice27xr21
def slice27xr19 : Delivery := part27z532 ++ slice27xr20
def slice27xr18 : Delivery := part27z504 ++ slice27xr19
def slice27xr17 : Delivery := part27z476 ++ slice27xr18
def slice27xr16 : Delivery := part27z448 ++ slice27xr17
def slice27xr15 : Delivery := part27z420 ++ slice27xr16
def slice27xr14 : Delivery := part27z392 ++ slice27xr15
def slice27xr13 : Delivery := part27z364 ++ slice27xr14
def slice27xr12 : Delivery := part27z336 ++ slice27xr13
def slice27xr11 : Delivery := part27z308 ++ slice27xr12
def slice27xr10 : Delivery := part27z280 ++ slice27xr11
def slice27xr9 : Delivery := part27z252 ++ slice27xr10
def slice27xr8 : Delivery := part27z224 ++ slice27xr9
def slice27xr7 : Delivery := part27z196 ++ slice27xr8
def slice27xr6 : Delivery := part27z168 ++ slice27xr7
def slice27xr5 : Delivery := part27z140 ++ slice27xr6
def slice27xr4 : Delivery := part27z112 ++ slice27xr5
def slice27xr3 : Delivery := part27z84 ++ slice27xr4
def slice27xr2 : Delivery := part27z56 ++ slice27xr3
def slice27xr1 : Delivery := part27z28 ++ slice27xr2
def slice27xr0 : Delivery := part27z0 ++ slice27xr1
theorem slice27xa0 : InsideAt 1995 slice27xr0 := by
  have h := package1995
  simp only [parcels27,List.append_assoc] at h
  exact h
theorem page1995 : InsideAt 1995 part27z0 := InsideAt.left (d:=part27z0) (e:=slice27xr1) slice27xa0
theorem slice27xa1 : InsideAt 2023 slice27xr1 :=
  InsideAt.right (d:=part27z0) (e:=slice27xr1) slice27xa0 (by decide +kernel)
theorem page2023 : InsideAt 2023 part27z28 := InsideAt.left (d:=part27z28) (e:=slice27xr2) slice27xa1
theorem slice27xa2 : InsideAt 2051 slice27xr2 :=
  InsideAt.right (d:=part27z28) (e:=slice27xr2) slice27xa1 (by decide +kernel)
theorem page2051 : InsideAt 2051 part27z56 := InsideAt.left (d:=part27z56) (e:=slice27xr3) slice27xa2
theorem slice27xa3 : InsideAt 2079 slice27xr3 :=
  InsideAt.right (d:=part27z56) (e:=slice27xr3) slice27xa2 (by decide +kernel)
theorem page2079 : InsideAt 2079 part27z84 := InsideAt.left (d:=part27z84) (e:=slice27xr4) slice27xa3
theorem slice27xa4 : InsideAt 2107 slice27xr4 :=
  InsideAt.right (d:=part27z84) (e:=slice27xr4) slice27xa3 (by decide +kernel)
theorem page2107 : InsideAt 2107 part27z112 := InsideAt.left (d:=part27z112) (e:=slice27xr5) slice27xa4
theorem slice27xa5 : InsideAt 2135 slice27xr5 :=
  InsideAt.right (d:=part27z112) (e:=slice27xr5) slice27xa4 (by decide +kernel)
theorem page2135 : InsideAt 2135 part27z140 := InsideAt.left (d:=part27z140) (e:=slice27xr6) slice27xa5
theorem slice27xa6 : InsideAt 2163 slice27xr6 :=
  InsideAt.right (d:=part27z140) (e:=slice27xr6) slice27xa5 (by decide +kernel)
theorem page2163 : InsideAt 2163 part27z168 := InsideAt.left (d:=part27z168) (e:=slice27xr7) slice27xa6
theorem slice27xa7 : InsideAt 2191 slice27xr7 :=
  InsideAt.right (d:=part27z168) (e:=slice27xr7) slice27xa6 (by decide +kernel)
theorem page2191 : InsideAt 2191 part27z196 := InsideAt.left (d:=part27z196) (e:=slice27xr8) slice27xa7
theorem slice27xa8 : InsideAt 2219 slice27xr8 :=
  InsideAt.right (d:=part27z196) (e:=slice27xr8) slice27xa7 (by decide +kernel)
theorem page2219 : InsideAt 2219 part27z224 := InsideAt.left (d:=part27z224) (e:=slice27xr9) slice27xa8
theorem slice27xa9 : InsideAt 2247 slice27xr9 :=
  InsideAt.right (d:=part27z224) (e:=slice27xr9) slice27xa8 (by decide +kernel)
theorem page2247 : InsideAt 2247 part27z252 := InsideAt.left (d:=part27z252) (e:=slice27xr10) slice27xa9
theorem slice27xa10 : InsideAt 2275 slice27xr10 :=
  InsideAt.right (d:=part27z252) (e:=slice27xr10) slice27xa9 (by decide +kernel)
theorem page2275 : InsideAt 2275 part27z280 := InsideAt.left (d:=part27z280) (e:=slice27xr11) slice27xa10
theorem slice27xa11 : InsideAt 2303 slice27xr11 :=
  InsideAt.right (d:=part27z280) (e:=slice27xr11) slice27xa10 (by decide +kernel)
theorem page2303 : InsideAt 2303 part27z308 := InsideAt.left (d:=part27z308) (e:=slice27xr12) slice27xa11
theorem slice27xa12 : InsideAt 2331 slice27xr12 :=
  InsideAt.right (d:=part27z308) (e:=slice27xr12) slice27xa11 (by decide +kernel)
theorem page2331 : InsideAt 2331 part27z336 := InsideAt.left (d:=part27z336) (e:=slice27xr13) slice27xa12
theorem slice27xa13 : InsideAt 2359 slice27xr13 :=
  InsideAt.right (d:=part27z336) (e:=slice27xr13) slice27xa12 (by decide +kernel)
theorem page2359 : InsideAt 2359 part27z364 := InsideAt.left (d:=part27z364) (e:=slice27xr14) slice27xa13
theorem slice27xa14 : InsideAt 2387 slice27xr14 :=
  InsideAt.right (d:=part27z364) (e:=slice27xr14) slice27xa13 (by decide +kernel)
theorem page2387 : InsideAt 2387 part27z392 := InsideAt.left (d:=part27z392) (e:=slice27xr15) slice27xa14
theorem slice27xa15 : InsideAt 2415 slice27xr15 :=
  InsideAt.right (d:=part27z392) (e:=slice27xr15) slice27xa14 (by decide +kernel)
theorem page2415 : InsideAt 2415 part27z420 := InsideAt.left (d:=part27z420) (e:=slice27xr16) slice27xa15
theorem slice27xa16 : InsideAt 2443 slice27xr16 :=
  InsideAt.right (d:=part27z420) (e:=slice27xr16) slice27xa15 (by decide +kernel)
theorem page2443 : InsideAt 2443 part27z448 := InsideAt.left (d:=part27z448) (e:=slice27xr17) slice27xa16
theorem slice27xa17 : InsideAt 2471 slice27xr17 :=
  InsideAt.right (d:=part27z448) (e:=slice27xr17) slice27xa16 (by decide +kernel)
theorem page2471 : InsideAt 2471 part27z476 := InsideAt.left (d:=part27z476) (e:=slice27xr18) slice27xa17
theorem slice27xa18 : InsideAt 2499 slice27xr18 :=
  InsideAt.right (d:=part27z476) (e:=slice27xr18) slice27xa17 (by decide +kernel)
theorem page2499 : InsideAt 2499 part27z504 := InsideAt.left (d:=part27z504) (e:=slice27xr19) slice27xa18
theorem slice27xa19 : InsideAt 2527 slice27xr19 :=
  InsideAt.right (d:=part27z504) (e:=slice27xr19) slice27xa18 (by decide +kernel)
theorem page2527 : InsideAt 2527 part27z532 := InsideAt.left (d:=part27z532) (e:=slice27xr20) slice27xa19
theorem slice27xa20 : InsideAt 2555 slice27xr20 :=
  InsideAt.right (d:=part27z532) (e:=slice27xr20) slice27xa19 (by decide +kernel)
theorem page2555 : InsideAt 2555 part27z560 := InsideAt.left (d:=part27z560) (e:=slice27xr21) slice27xa20
theorem slice27xa21 : InsideAt 2583 slice27xr21 :=
  InsideAt.right (d:=part27z560) (e:=slice27xr21) slice27xa20 (by decide +kernel)
theorem page2583 : InsideAt 2583 part27z588 := InsideAt.left (d:=part27z588) (e:=slice27xr22) slice27xa21
theorem slice27xa22 : InsideAt 2611 slice27xr22 :=
  InsideAt.right (d:=part27z588) (e:=slice27xr22) slice27xa21 (by decide +kernel)
theorem page2611 : InsideAt 2611 part27z616 := InsideAt.left (d:=part27z616) (e:=slice27xr23) slice27xa22
theorem slice27xa23 : InsideAt 2639 slice27xr23 :=
  InsideAt.right (d:=part27z616) (e:=slice27xr23) slice27xa22 (by decide +kernel)
theorem page2639 : InsideAt 2639 part27z644 := InsideAt.left (d:=part27z644) (e:=slice27xr24) slice27xa23
theorem slice27xa24 : InsideAt 2667 slice27xr24 :=
  InsideAt.right (d:=part27z644) (e:=slice27xr24) slice27xa23 (by decide +kernel)
theorem page2667 : InsideAt 2667 part27z672 := InsideAt.left (d:=part27z672) (e:=slice27xr25) slice27xa24
theorem slice27xa25 : InsideAt 2695 slice27xr25 :=
  InsideAt.right (d:=part27z672) (e:=slice27xr25) slice27xa24 (by decide +kernel)
theorem page2695 : InsideAt 2695 part27z700 := InsideAt.left (d:=part27z700) (e:=slice27xr26) slice27xa25
theorem slice27xa26 : InsideAt 2723 slice27xr26 :=
  InsideAt.right (d:=part27z700) (e:=slice27xr26) slice27xa25 (by decide +kernel)
theorem page2723 : InsideAt 2723 part27z728 := InsideAt.left (d:=part27z728) (e:=slice27xr27) slice27xa26
theorem slice27xa27 : InsideAt 2751 slice27xr27 :=
  InsideAt.right (d:=part27z728) (e:=slice27xr27) slice27xa26 (by decide +kernel)
theorem page2751 : InsideAt 2751 part27z756 := InsideAt.left (d:=part27z756) (e:=slice27xr28) slice27xa27
theorem slice27xa28 : InsideAt 2779 slice27xr28 :=
  InsideAt.right (d:=part27z756) (e:=slice27xr28) slice27xa27 (by decide +kernel)
theorem page2779 : InsideAt 2779 part27z784 := InsideAt.left (d:=part27z784) (e:=slice27xr29) slice27xa28
theorem slice27xa29 : InsideAt 2807 slice27xr29 :=
  InsideAt.right (d:=part27z784) (e:=slice27xr29) slice27xa28 (by decide +kernel)
theorem page2807 : InsideAt 2807 part27z812 := InsideAt.left (d:=part27z812) (e:=slice27xr30) slice27xa29
theorem slice27xa30 : InsideAt 2835 slice27xr30 :=
  InsideAt.right (d:=part27z812) (e:=slice27xr30) slice27xa29 (by decide +kernel)
theorem page2835 : InsideAt 2835 part27z840 := InsideAt.left (d:=part27z840) (e:=slice27xr31) slice27xa30
theorem slice27xa31 : InsideAt 2863 slice27xr31 :=
  InsideAt.right (d:=part27z840) (e:=slice27xr31) slice27xa30 (by decide +kernel)
theorem page2863 : InsideAt 2863 part27z868 := InsideAt.left (d:=part27z868) (e:=slice27xr32) slice27xa31
theorem slice27xa32 : InsideAt 2891 slice27xr32 :=
  InsideAt.right (d:=part27z868) (e:=slice27xr32) slice27xa31 (by decide +kernel)
theorem page2891 : InsideAt 2891 part27z896 := InsideAt.left (d:=part27z896) (e:=slice27xr33) slice27xa32
theorem slice27xa33 : InsideAt 2919 slice27xr33 :=
  InsideAt.right (d:=part27z896) (e:=slice27xr33) slice27xa32 (by decide +kernel)
theorem page2919 : InsideAt 2919 part27z924 := InsideAt.left (d:=part27z924) (e:=slice27xr34) slice27xa33
theorem slice27xa34 : InsideAt 2947 slice27xr34 :=
  InsideAt.right (d:=part27z924) (e:=slice27xr34) slice27xa33 (by decide +kernel)
theorem page2947 : InsideAt 2947 part27z952 := InsideAt.left (d:=part27z952) (e:=slice27xr35) slice27xa34
theorem slice27xa35 : InsideAt 2975 slice27xr35 :=
  InsideAt.right (d:=part27z952) (e:=slice27xr35) slice27xa34 (by decide +kernel)
theorem page2975 : InsideAt 2975 part27z980 := InsideAt.left (d:=part27z980) (e:=slice27xr36) slice27xa35
theorem slice27xa36 : InsideAt 3003 slice27xr36 :=
  InsideAt.right (d:=part27z980) (e:=slice27xr36) slice27xa35 (by decide +kernel)
theorem page3003 : InsideAt 3003 part27z1008 := InsideAt.left (d:=part27z1008) (e:=slice27xr37) slice27xa36
theorem slice27xa37 : InsideAt 3031 slice27xr37 :=
  InsideAt.right (d:=part27z1008) (e:=slice27xr37) slice27xa36 (by decide +kernel)
theorem page3031 : InsideAt 3031 part27z1036 := InsideAt.left (d:=part27z1036) (e:=slice27xr38) slice27xa37
theorem slice27xa38 : InsideAt 3059 slice27xr38 :=
  InsideAt.right (d:=part27z1036) (e:=slice27xr38) slice27xa37 (by decide +kernel)
theorem page3059 : InsideAt 3059 part27z1064 := InsideAt.left (d:=part27z1064) (e:=slice27xr39) slice27xa38
theorem slice27xa39 : InsideAt 3087 slice27xr39 :=
  InsideAt.right (d:=part27z1064) (e:=slice27xr39) slice27xa38 (by decide +kernel)
theorem page3087 : InsideAt 3087 part27z1092 := InsideAt.left (d:=part27z1092) (e:=slice27xr40) slice27xa39
theorem slice27xa40 : InsideAt 3115 slice27xr40 :=
  InsideAt.right (d:=part27z1092) (e:=slice27xr40) slice27xa39 (by decide +kernel)
theorem page3115 : InsideAt 3115 part27z1120 := InsideAt.left (d:=part27z1120) (e:=slice27xr41) slice27xa40
theorem slice27xa41 : InsideAt 3143 slice27xr41 :=
  InsideAt.right (d:=part27z1120) (e:=slice27xr41) slice27xa40 (by decide +kernel)
theorem page3143 : InsideAt 3143 part27z1148 := slice27xa41
def slice28xr58 : Delivery := part28z1624
def slice28xr57 : Delivery := part28z1596 ++ slice28xr58
def slice28xr56 : Delivery := part28z1568 ++ slice28xr57
def slice28xr55 : Delivery := part28z1540 ++ slice28xr56
def slice28xr54 : Delivery := part28z1512 ++ slice28xr55
def slice28xr53 : Delivery := part28z1484 ++ slice28xr54
def slice28xr52 : Delivery := part28z1456 ++ slice28xr53
def slice28xr51 : Delivery := part28z1428 ++ slice28xr52
def slice28xr50 : Delivery := part28z1400 ++ slice28xr51
def slice28xr49 : Delivery := part28z1372 ++ slice28xr50
def slice28xr48 : Delivery := part28z1344 ++ slice28xr49
def slice28xr47 : Delivery := part28z1316 ++ slice28xr48
def slice28xr46 : Delivery := part28z1288 ++ slice28xr47
def slice28xr45 : Delivery := part28z1260 ++ slice28xr46
def slice28xr44 : Delivery := part28z1232 ++ slice28xr45
def slice28xr43 : Delivery := part28z1204 ++ slice28xr44
def slice28xr42 : Delivery := part28z1176 ++ slice28xr43
def slice28xr41 : Delivery := part28z1148 ++ slice28xr42
def slice28xr40 : Delivery := part28z1120 ++ slice28xr41
def slice28xr39 : Delivery := part28z1092 ++ slice28xr40
def slice28xr38 : Delivery := part28z1064 ++ slice28xr39
def slice28xr37 : Delivery := part28z1036 ++ slice28xr38
def slice28xr36 : Delivery := part28z1008 ++ slice28xr37
def slice28xr35 : Delivery := part28z980 ++ slice28xr36
def slice28xr34 : Delivery := part28z952 ++ slice28xr35
def slice28xr33 : Delivery := part28z924 ++ slice28xr34
def slice28xr32 : Delivery := part28z896 ++ slice28xr33
def slice28xr31 : Delivery := part28z868 ++ slice28xr32
def slice28xr30 : Delivery := part28z840 ++ slice28xr31
def slice28xr29 : Delivery := part28z812 ++ slice28xr30
def slice28xr28 : Delivery := part28z784 ++ slice28xr29
def slice28xr27 : Delivery := part28z756 ++ slice28xr28
def slice28xr26 : Delivery := part28z728 ++ slice28xr27
def slice28xr25 : Delivery := part28z700 ++ slice28xr26
def slice28xr24 : Delivery := part28z672 ++ slice28xr25
def slice28xr23 : Delivery := part28z644 ++ slice28xr24
def slice28xr22 : Delivery := part28z616 ++ slice28xr23
def slice28xr21 : Delivery := part28z588 ++ slice28xr22
def slice28xr20 : Delivery := part28z560 ++ slice28xr21
def slice28xr19 : Delivery := part28z532 ++ slice28xr20
def slice28xr18 : Delivery := part28z504 ++ slice28xr19
def slice28xr17 : Delivery := part28z476 ++ slice28xr18
def slice28xr16 : Delivery := part28z448 ++ slice28xr17
def slice28xr15 : Delivery := part28z420 ++ slice28xr16
def slice28xr14 : Delivery := part28z392 ++ slice28xr15
def slice28xr13 : Delivery := part28z364 ++ slice28xr14
def slice28xr12 : Delivery := part28z336 ++ slice28xr13
def slice28xr11 : Delivery := part28z308 ++ slice28xr12
def slice28xr10 : Delivery := part28z280 ++ slice28xr11
def slice28xr9 : Delivery := part28z252 ++ slice28xr10
def slice28xr8 : Delivery := part28z224 ++ slice28xr9
def slice28xr7 : Delivery := part28z196 ++ slice28xr8
def slice28xr6 : Delivery := part28z168 ++ slice28xr7
def slice28xr5 : Delivery := part28z140 ++ slice28xr6
def slice28xr4 : Delivery := part28z112 ++ slice28xr5
def slice28xr3 : Delivery := part28z84 ++ slice28xr4
def slice28xr2 : Delivery := part28z56 ++ slice28xr3
def slice28xr1 : Delivery := part28z28 ++ slice28xr2
def slice28xr0 : Delivery := part28z0 ++ slice28xr1
theorem slice28xa0 : InsideAt 3148 slice28xr0 := by
  have h := package3148
  simp only [parcels28,List.append_assoc] at h
  exact h
theorem page3148 : InsideAt 3148 part28z0 := InsideAt.left (d:=part28z0) (e:=slice28xr1) slice28xa0
theorem slice28xa1 : InsideAt 3176 slice28xr1 :=
  InsideAt.right (d:=part28z0) (e:=slice28xr1) slice28xa0 (by decide +kernel)
theorem page3176 : InsideAt 3176 part28z28 := InsideAt.left (d:=part28z28) (e:=slice28xr2) slice28xa1
theorem slice28xa2 : InsideAt 3204 slice28xr2 :=
  InsideAt.right (d:=part28z28) (e:=slice28xr2) slice28xa1 (by decide +kernel)
theorem page3204 : InsideAt 3204 part28z56 := InsideAt.left (d:=part28z56) (e:=slice28xr3) slice28xa2
theorem slice28xa3 : InsideAt 3232 slice28xr3 :=
  InsideAt.right (d:=part28z56) (e:=slice28xr3) slice28xa2 (by decide +kernel)
theorem page3232 : InsideAt 3232 part28z84 := InsideAt.left (d:=part28z84) (e:=slice28xr4) slice28xa3
theorem slice28xa4 : InsideAt 3260 slice28xr4 :=
  InsideAt.right (d:=part28z84) (e:=slice28xr4) slice28xa3 (by decide +kernel)
theorem page3260 : InsideAt 3260 part28z112 := InsideAt.left (d:=part28z112) (e:=slice28xr5) slice28xa4
theorem slice28xa5 : InsideAt 3288 slice28xr5 :=
  InsideAt.right (d:=part28z112) (e:=slice28xr5) slice28xa4 (by decide +kernel)
theorem page3288 : InsideAt 3288 part28z140 := InsideAt.left (d:=part28z140) (e:=slice28xr6) slice28xa5
theorem slice28xa6 : InsideAt 3316 slice28xr6 :=
  InsideAt.right (d:=part28z140) (e:=slice28xr6) slice28xa5 (by decide +kernel)
theorem page3316 : InsideAt 3316 part28z168 := InsideAt.left (d:=part28z168) (e:=slice28xr7) slice28xa6
theorem slice28xa7 : InsideAt 3344 slice28xr7 :=
  InsideAt.right (d:=part28z168) (e:=slice28xr7) slice28xa6 (by decide +kernel)
theorem page3344 : InsideAt 3344 part28z196 := InsideAt.left (d:=part28z196) (e:=slice28xr8) slice28xa7
theorem slice28xa8 : InsideAt 3372 slice28xr8 :=
  InsideAt.right (d:=part28z196) (e:=slice28xr8) slice28xa7 (by decide +kernel)
theorem page3372 : InsideAt 3372 part28z224 := InsideAt.left (d:=part28z224) (e:=slice28xr9) slice28xa8
theorem slice28xa9 : InsideAt 3400 slice28xr9 :=
  InsideAt.right (d:=part28z224) (e:=slice28xr9) slice28xa8 (by decide +kernel)
theorem page3400 : InsideAt 3400 part28z252 := InsideAt.left (d:=part28z252) (e:=slice28xr10) slice28xa9
theorem slice28xa10 : InsideAt 3428 slice28xr10 :=
  InsideAt.right (d:=part28z252) (e:=slice28xr10) slice28xa9 (by decide +kernel)
theorem page3428 : InsideAt 3428 part28z280 := InsideAt.left (d:=part28z280) (e:=slice28xr11) slice28xa10
theorem slice28xa11 : InsideAt 3456 slice28xr11 :=
  InsideAt.right (d:=part28z280) (e:=slice28xr11) slice28xa10 (by decide +kernel)
theorem page3456 : InsideAt 3456 part28z308 := InsideAt.left (d:=part28z308) (e:=slice28xr12) slice28xa11
theorem slice28xa12 : InsideAt 3484 slice28xr12 :=
  InsideAt.right (d:=part28z308) (e:=slice28xr12) slice28xa11 (by decide +kernel)
theorem page3484 : InsideAt 3484 part28z336 := InsideAt.left (d:=part28z336) (e:=slice28xr13) slice28xa12
theorem slice28xa13 : InsideAt 3512 slice28xr13 :=
  InsideAt.right (d:=part28z336) (e:=slice28xr13) slice28xa12 (by decide +kernel)
theorem page3512 : InsideAt 3512 part28z364 := InsideAt.left (d:=part28z364) (e:=slice28xr14) slice28xa13
theorem slice28xa14 : InsideAt 3540 slice28xr14 :=
  InsideAt.right (d:=part28z364) (e:=slice28xr14) slice28xa13 (by decide +kernel)
theorem page3540 : InsideAt 3540 part28z392 := InsideAt.left (d:=part28z392) (e:=slice28xr15) slice28xa14
theorem slice28xa15 : InsideAt 3568 slice28xr15 :=
  InsideAt.right (d:=part28z392) (e:=slice28xr15) slice28xa14 (by decide +kernel)
theorem page3568 : InsideAt 3568 part28z420 := InsideAt.left (d:=part28z420) (e:=slice28xr16) slice28xa15
theorem slice28xa16 : InsideAt 3596 slice28xr16 :=
  InsideAt.right (d:=part28z420) (e:=slice28xr16) slice28xa15 (by decide +kernel)
theorem page3596 : InsideAt 3596 part28z448 := InsideAt.left (d:=part28z448) (e:=slice28xr17) slice28xa16
theorem slice28xa17 : InsideAt 3624 slice28xr17 :=
  InsideAt.right (d:=part28z448) (e:=slice28xr17) slice28xa16 (by decide +kernel)
theorem page3624 : InsideAt 3624 part28z476 := InsideAt.left (d:=part28z476) (e:=slice28xr18) slice28xa17
theorem slice28xa18 : InsideAt 3652 slice28xr18 :=
  InsideAt.right (d:=part28z476) (e:=slice28xr18) slice28xa17 (by decide +kernel)
theorem page3652 : InsideAt 3652 part28z504 := InsideAt.left (d:=part28z504) (e:=slice28xr19) slice28xa18
theorem slice28xa19 : InsideAt 3680 slice28xr19 :=
  InsideAt.right (d:=part28z504) (e:=slice28xr19) slice28xa18 (by decide +kernel)
theorem page3680 : InsideAt 3680 part28z532 := InsideAt.left (d:=part28z532) (e:=slice28xr20) slice28xa19
theorem slice28xa20 : InsideAt 3708 slice28xr20 :=
  InsideAt.right (d:=part28z532) (e:=slice28xr20) slice28xa19 (by decide +kernel)
theorem page3708 : InsideAt 3708 part28z560 := InsideAt.left (d:=part28z560) (e:=slice28xr21) slice28xa20
theorem slice28xa21 : InsideAt 3736 slice28xr21 :=
  InsideAt.right (d:=part28z560) (e:=slice28xr21) slice28xa20 (by decide +kernel)
theorem page3736 : InsideAt 3736 part28z588 := InsideAt.left (d:=part28z588) (e:=slice28xr22) slice28xa21
theorem slice28xa22 : InsideAt 3764 slice28xr22 :=
  InsideAt.right (d:=part28z588) (e:=slice28xr22) slice28xa21 (by decide +kernel)
theorem page3764 : InsideAt 3764 part28z616 := InsideAt.left (d:=part28z616) (e:=slice28xr23) slice28xa22
theorem slice28xa23 : InsideAt 3792 slice28xr23 :=
  InsideAt.right (d:=part28z616) (e:=slice28xr23) slice28xa22 (by decide +kernel)
theorem page3792 : InsideAt 3792 part28z644 := InsideAt.left (d:=part28z644) (e:=slice28xr24) slice28xa23
theorem slice28xa24 : InsideAt 3820 slice28xr24 :=
  InsideAt.right (d:=part28z644) (e:=slice28xr24) slice28xa23 (by decide +kernel)
theorem page3820 : InsideAt 3820 part28z672 := InsideAt.left (d:=part28z672) (e:=slice28xr25) slice28xa24
theorem slice28xa25 : InsideAt 3848 slice28xr25 :=
  InsideAt.right (d:=part28z672) (e:=slice28xr25) slice28xa24 (by decide +kernel)
theorem page3848 : InsideAt 3848 part28z700 := InsideAt.left (d:=part28z700) (e:=slice28xr26) slice28xa25
theorem slice28xa26 : InsideAt 3876 slice28xr26 :=
  InsideAt.right (d:=part28z700) (e:=slice28xr26) slice28xa25 (by decide +kernel)
theorem page3876 : InsideAt 3876 part28z728 := InsideAt.left (d:=part28z728) (e:=slice28xr27) slice28xa26
theorem slice28xa27 : InsideAt 3904 slice28xr27 :=
  InsideAt.right (d:=part28z728) (e:=slice28xr27) slice28xa26 (by decide +kernel)
theorem page3904 : InsideAt 3904 part28z756 := InsideAt.left (d:=part28z756) (e:=slice28xr28) slice28xa27
theorem slice28xa28 : InsideAt 3932 slice28xr28 :=
  InsideAt.right (d:=part28z756) (e:=slice28xr28) slice28xa27 (by decide +kernel)
theorem page3932 : InsideAt 3932 part28z784 := InsideAt.left (d:=part28z784) (e:=slice28xr29) slice28xa28
theorem slice28xa29 : InsideAt 3960 slice28xr29 :=
  InsideAt.right (d:=part28z784) (e:=slice28xr29) slice28xa28 (by decide +kernel)
theorem page3960 : InsideAt 3960 part28z812 := InsideAt.left (d:=part28z812) (e:=slice28xr30) slice28xa29
theorem slice28xa30 : InsideAt 3988 slice28xr30 :=
  InsideAt.right (d:=part28z812) (e:=slice28xr30) slice28xa29 (by decide +kernel)
theorem page3988 : InsideAt 3988 part28z840 := InsideAt.left (d:=part28z840) (e:=slice28xr31) slice28xa30
theorem slice28xa31 : InsideAt 4016 slice28xr31 :=
  InsideAt.right (d:=part28z840) (e:=slice28xr31) slice28xa30 (by decide +kernel)
theorem page4016 : InsideAt 4016 part28z868 := InsideAt.left (d:=part28z868) (e:=slice28xr32) slice28xa31
theorem slice28xa32 : InsideAt 4044 slice28xr32 :=
  InsideAt.right (d:=part28z868) (e:=slice28xr32) slice28xa31 (by decide +kernel)
theorem page4044 : InsideAt 4044 part28z896 := InsideAt.left (d:=part28z896) (e:=slice28xr33) slice28xa32
theorem slice28xa33 : InsideAt 4072 slice28xr33 :=
  InsideAt.right (d:=part28z896) (e:=slice28xr33) slice28xa32 (by decide +kernel)
theorem page4072 : InsideAt 4072 part28z924 := InsideAt.left (d:=part28z924) (e:=slice28xr34) slice28xa33
theorem slice28xa34 : InsideAt 4100 slice28xr34 :=
  InsideAt.right (d:=part28z924) (e:=slice28xr34) slice28xa33 (by decide +kernel)
theorem page4100 : InsideAt 4100 part28z952 := InsideAt.left (d:=part28z952) (e:=slice28xr35) slice28xa34
theorem slice28xa35 : InsideAt 4128 slice28xr35 :=
  InsideAt.right (d:=part28z952) (e:=slice28xr35) slice28xa34 (by decide +kernel)
theorem page4128 : InsideAt 4128 part28z980 := InsideAt.left (d:=part28z980) (e:=slice28xr36) slice28xa35
theorem slice28xa36 : InsideAt 4156 slice28xr36 :=
  InsideAt.right (d:=part28z980) (e:=slice28xr36) slice28xa35 (by decide +kernel)
theorem page4156 : InsideAt 4156 part28z1008 := InsideAt.left (d:=part28z1008) (e:=slice28xr37) slice28xa36
theorem slice28xa37 : InsideAt 4184 slice28xr37 :=
  InsideAt.right (d:=part28z1008) (e:=slice28xr37) slice28xa36 (by decide +kernel)
theorem page4184 : InsideAt 4184 part28z1036 := InsideAt.left (d:=part28z1036) (e:=slice28xr38) slice28xa37
theorem slice28xa38 : InsideAt 4212 slice28xr38 :=
  InsideAt.right (d:=part28z1036) (e:=slice28xr38) slice28xa37 (by decide +kernel)
theorem page4212 : InsideAt 4212 part28z1064 := InsideAt.left (d:=part28z1064) (e:=slice28xr39) slice28xa38
theorem slice28xa39 : InsideAt 4240 slice28xr39 :=
  InsideAt.right (d:=part28z1064) (e:=slice28xr39) slice28xa38 (by decide +kernel)
theorem page4240 : InsideAt 4240 part28z1092 := InsideAt.left (d:=part28z1092) (e:=slice28xr40) slice28xa39
theorem slice28xa40 : InsideAt 4268 slice28xr40 :=
  InsideAt.right (d:=part28z1092) (e:=slice28xr40) slice28xa39 (by decide +kernel)
theorem page4268 : InsideAt 4268 part28z1120 := InsideAt.left (d:=part28z1120) (e:=slice28xr41) slice28xa40
theorem slice28xa41 : InsideAt 4296 slice28xr41 :=
  InsideAt.right (d:=part28z1120) (e:=slice28xr41) slice28xa40 (by decide +kernel)
theorem page4296 : InsideAt 4296 part28z1148 := InsideAt.left (d:=part28z1148) (e:=slice28xr42) slice28xa41
theorem slice28xa42 : InsideAt 4324 slice28xr42 :=
  InsideAt.right (d:=part28z1148) (e:=slice28xr42) slice28xa41 (by decide +kernel)
theorem page4324 : InsideAt 4324 part28z1176 := InsideAt.left (d:=part28z1176) (e:=slice28xr43) slice28xa42
theorem slice28xa43 : InsideAt 4352 slice28xr43 :=
  InsideAt.right (d:=part28z1176) (e:=slice28xr43) slice28xa42 (by decide +kernel)
theorem page4352 : InsideAt 4352 part28z1204 := InsideAt.left (d:=part28z1204) (e:=slice28xr44) slice28xa43
theorem slice28xa44 : InsideAt 4380 slice28xr44 :=
  InsideAt.right (d:=part28z1204) (e:=slice28xr44) slice28xa43 (by decide +kernel)
theorem page4380 : InsideAt 4380 part28z1232 := InsideAt.left (d:=part28z1232) (e:=slice28xr45) slice28xa44
theorem slice28xa45 : InsideAt 4408 slice28xr45 :=
  InsideAt.right (d:=part28z1232) (e:=slice28xr45) slice28xa44 (by decide +kernel)
theorem page4408 : InsideAt 4408 part28z1260 := InsideAt.left (d:=part28z1260) (e:=slice28xr46) slice28xa45
theorem slice28xa46 : InsideAt 4436 slice28xr46 :=
  InsideAt.right (d:=part28z1260) (e:=slice28xr46) slice28xa45 (by decide +kernel)
theorem page4436 : InsideAt 4436 part28z1288 := InsideAt.left (d:=part28z1288) (e:=slice28xr47) slice28xa46
theorem slice28xa47 : InsideAt 4464 slice28xr47 :=
  InsideAt.right (d:=part28z1288) (e:=slice28xr47) slice28xa46 (by decide +kernel)
theorem page4464 : InsideAt 4464 part28z1316 := InsideAt.left (d:=part28z1316) (e:=slice28xr48) slice28xa47
theorem slice28xa48 : InsideAt 4492 slice28xr48 :=
  InsideAt.right (d:=part28z1316) (e:=slice28xr48) slice28xa47 (by decide +kernel)
theorem page4492 : InsideAt 4492 part28z1344 := InsideAt.left (d:=part28z1344) (e:=slice28xr49) slice28xa48
theorem slice28xa49 : InsideAt 4520 slice28xr49 :=
  InsideAt.right (d:=part28z1344) (e:=slice28xr49) slice28xa48 (by decide +kernel)
theorem page4520 : InsideAt 4520 part28z1372 := InsideAt.left (d:=part28z1372) (e:=slice28xr50) slice28xa49
theorem slice28xa50 : InsideAt 4548 slice28xr50 :=
  InsideAt.right (d:=part28z1372) (e:=slice28xr50) slice28xa49 (by decide +kernel)
theorem page4548 : InsideAt 4548 part28z1400 := InsideAt.left (d:=part28z1400) (e:=slice28xr51) slice28xa50
theorem slice28xa51 : InsideAt 4576 slice28xr51 :=
  InsideAt.right (d:=part28z1400) (e:=slice28xr51) slice28xa50 (by decide +kernel)
theorem page4576 : InsideAt 4576 part28z1428 := InsideAt.left (d:=part28z1428) (e:=slice28xr52) slice28xa51
theorem slice28xa52 : InsideAt 4604 slice28xr52 :=
  InsideAt.right (d:=part28z1428) (e:=slice28xr52) slice28xa51 (by decide +kernel)
theorem page4604 : InsideAt 4604 part28z1456 := InsideAt.left (d:=part28z1456) (e:=slice28xr53) slice28xa52
theorem slice28xa53 : InsideAt 4632 slice28xr53 :=
  InsideAt.right (d:=part28z1456) (e:=slice28xr53) slice28xa52 (by decide +kernel)
theorem page4632 : InsideAt 4632 part28z1484 := InsideAt.left (d:=part28z1484) (e:=slice28xr54) slice28xa53
theorem slice28xa54 : InsideAt 4660 slice28xr54 :=
  InsideAt.right (d:=part28z1484) (e:=slice28xr54) slice28xa53 (by decide +kernel)
theorem page4660 : InsideAt 4660 part28z1512 := InsideAt.left (d:=part28z1512) (e:=slice28xr55) slice28xa54
theorem slice28xa55 : InsideAt 4688 slice28xr55 :=
  InsideAt.right (d:=part28z1512) (e:=slice28xr55) slice28xa54 (by decide +kernel)
theorem page4688 : InsideAt 4688 part28z1540 := InsideAt.left (d:=part28z1540) (e:=slice28xr56) slice28xa55
theorem slice28xa56 : InsideAt 4716 slice28xr56 :=
  InsideAt.right (d:=part28z1540) (e:=slice28xr56) slice28xa55 (by decide +kernel)
theorem page4716 : InsideAt 4716 part28z1568 := InsideAt.left (d:=part28z1568) (e:=slice28xr57) slice28xa56
theorem slice28xa57 : InsideAt 4744 slice28xr57 :=
  InsideAt.right (d:=part28z1568) (e:=slice28xr57) slice28xa56 (by decide +kernel)
theorem page4744 : InsideAt 4744 part28z1596 := InsideAt.left (d:=part28z1596) (e:=slice28xr58) slice28xa57
theorem slice28xa58 : InsideAt 4772 slice28xr58 :=
  InsideAt.right (d:=part28z1596) (e:=slice28xr58) slice28xa57 (by decide +kernel)
theorem page4772 : InsideAt 4772 part28z1624 := slice28xa58
def slice29xr7 : Delivery := part29z196
def slice29xr6 : Delivery := part29z168 ++ slice29xr7
def slice29xr5 : Delivery := part29z140 ++ slice29xr6
def slice29xr4 : Delivery := part29z112 ++ slice29xr5
def slice29xr3 : Delivery := part29z84 ++ slice29xr4
def slice29xr2 : Delivery := part29z56 ++ slice29xr3
def slice29xr1 : Delivery := part29z28 ++ slice29xr2
def slice29xr0 : Delivery := part29z0 ++ slice29xr1
theorem slice29xa0 : InsideAt 4791 slice29xr0 := by
  have h := package4791
  simp only [parcels29,List.append_assoc] at h
  exact h
theorem page4791 : InsideAt 4791 part29z0 := InsideAt.left (d:=part29z0) (e:=slice29xr1) slice29xa0
theorem slice29xa1 : InsideAt 4819 slice29xr1 :=
  InsideAt.right (d:=part29z0) (e:=slice29xr1) slice29xa0 (by decide +kernel)
theorem page4819 : InsideAt 4819 part29z28 := InsideAt.left (d:=part29z28) (e:=slice29xr2) slice29xa1
theorem slice29xa2 : InsideAt 4847 slice29xr2 :=
  InsideAt.right (d:=part29z28) (e:=slice29xr2) slice29xa1 (by decide +kernel)
theorem page4847 : InsideAt 4847 part29z56 := InsideAt.left (d:=part29z56) (e:=slice29xr3) slice29xa2
theorem slice29xa3 : InsideAt 4875 slice29xr3 :=
  InsideAt.right (d:=part29z56) (e:=slice29xr3) slice29xa2 (by decide +kernel)
theorem page4875 : InsideAt 4875 part29z84 := InsideAt.left (d:=part29z84) (e:=slice29xr4) slice29xa3
theorem slice29xa4 : InsideAt 4903 slice29xr4 :=
  InsideAt.right (d:=part29z84) (e:=slice29xr4) slice29xa3 (by decide +kernel)
theorem page4903 : InsideAt 4903 part29z112 := InsideAt.left (d:=part29z112) (e:=slice29xr5) slice29xa4
theorem slice29xa5 : InsideAt 4931 slice29xr5 :=
  InsideAt.right (d:=part29z112) (e:=slice29xr5) slice29xa4 (by decide +kernel)
theorem page4931 : InsideAt 4931 part29z140 := InsideAt.left (d:=part29z140) (e:=slice29xr6) slice29xa5
theorem slice29xa6 : InsideAt 4959 slice29xr6 :=
  InsideAt.right (d:=part29z140) (e:=slice29xr6) slice29xa5 (by decide +kernel)
theorem page4959 : InsideAt 4959 part29z168 := InsideAt.left (d:=part29z168) (e:=slice29xr7) slice29xa6
theorem slice29xa7 : InsideAt 4987 slice29xr7 :=
  InsideAt.right (d:=part29z168) (e:=slice29xr7) slice29xa6 (by decide +kernel)
theorem page4987 : InsideAt 4987 part29z196 := slice29xa7
def slice30xr6 : Delivery := part30z168
def slice30xr5 : Delivery := part30z140 ++ slice30xr6
def slice30xr4 : Delivery := part30z112 ++ slice30xr5
def slice30xr3 : Delivery := part30z84 ++ slice30xr4
def slice30xr2 : Delivery := part30z56 ++ slice30xr3
def slice30xr1 : Delivery := part30z28 ++ slice30xr2
def slice30xr0 : Delivery := part30z0 ++ slice30xr1
theorem slice30xa0 : InsideAt 5013 slice30xr0 := by
  have h := package5013
  simp only [parcels30,List.append_assoc] at h
  exact h
theorem page5013 : InsideAt 5013 part30z0 := InsideAt.left (d:=part30z0) (e:=slice30xr1) slice30xa0
theorem slice30xa1 : InsideAt 5041 slice30xr1 :=
  InsideAt.right (d:=part30z0) (e:=slice30xr1) slice30xa0 (by decide +kernel)
theorem page5041 : InsideAt 5041 part30z28 := InsideAt.left (d:=part30z28) (e:=slice30xr2) slice30xa1
theorem slice30xa2 : InsideAt 5069 slice30xr2 :=
  InsideAt.right (d:=part30z28) (e:=slice30xr2) slice30xa1 (by decide +kernel)
theorem page5069 : InsideAt 5069 part30z56 := InsideAt.left (d:=part30z56) (e:=slice30xr3) slice30xa2
theorem slice30xa3 : InsideAt 5097 slice30xr3 :=
  InsideAt.right (d:=part30z56) (e:=slice30xr3) slice30xa2 (by decide +kernel)
theorem page5097 : InsideAt 5097 part30z84 := InsideAt.left (d:=part30z84) (e:=slice30xr4) slice30xa3
theorem slice30xa4 : InsideAt 5125 slice30xr4 :=
  InsideAt.right (d:=part30z84) (e:=slice30xr4) slice30xa3 (by decide +kernel)
theorem page5125 : InsideAt 5125 part30z112 := InsideAt.left (d:=part30z112) (e:=slice30xr5) slice30xa4
theorem slice30xa5 : InsideAt 5153 slice30xr5 :=
  InsideAt.right (d:=part30z112) (e:=slice30xr5) slice30xa4 (by decide +kernel)
theorem page5153 : InsideAt 5153 part30z140 := InsideAt.left (d:=part30z140) (e:=slice30xr6) slice30xa5
theorem slice30xa6 : InsideAt 5181 slice30xr6 :=
  InsideAt.right (d:=part30z140) (e:=slice30xr6) slice30xa5 (by decide +kernel)
theorem page5181 : InsideAt 5181 part30z168 := slice30xa6
def slice31xr13 : Delivery := part31z364
def slice31xr12 : Delivery := part31z336 ++ slice31xr13
def slice31xr11 : Delivery := part31z308 ++ slice31xr12
def slice31xr10 : Delivery := part31z280 ++ slice31xr11
def slice31xr9 : Delivery := part31z252 ++ slice31xr10
def slice31xr8 : Delivery := part31z224 ++ slice31xr9
def slice31xr7 : Delivery := part31z196 ++ slice31xr8
def slice31xr6 : Delivery := part31z168 ++ slice31xr7
def slice31xr5 : Delivery := part31z140 ++ slice31xr6
def slice31xr4 : Delivery := part31z112 ++ slice31xr5
def slice31xr3 : Delivery := part31z84 ++ slice31xr4
def slice31xr2 : Delivery := part31z56 ++ slice31xr3
def slice31xr1 : Delivery := part31z28 ++ slice31xr2
def slice31xr0 : Delivery := part31z0 ++ slice31xr1
theorem slice31xa0 : InsideAt 5203 slice31xr0 := by
  have h := package5203
  simp only [parcels31,List.append_assoc] at h
  exact h
theorem page5203 : InsideAt 5203 part31z0 := InsideAt.left (d:=part31z0) (e:=slice31xr1) slice31xa0
theorem slice31xa1 : InsideAt 5231 slice31xr1 :=
  InsideAt.right (d:=part31z0) (e:=slice31xr1) slice31xa0 (by decide +kernel)
theorem page5231 : InsideAt 5231 part31z28 := InsideAt.left (d:=part31z28) (e:=slice31xr2) slice31xa1
theorem slice31xa2 : InsideAt 5259 slice31xr2 :=
  InsideAt.right (d:=part31z28) (e:=slice31xr2) slice31xa1 (by decide +kernel)
theorem page5259 : InsideAt 5259 part31z56 := InsideAt.left (d:=part31z56) (e:=slice31xr3) slice31xa2
theorem slice31xa3 : InsideAt 5287 slice31xr3 :=
  InsideAt.right (d:=part31z56) (e:=slice31xr3) slice31xa2 (by decide +kernel)
theorem page5287 : InsideAt 5287 part31z84 := InsideAt.left (d:=part31z84) (e:=slice31xr4) slice31xa3
theorem slice31xa4 : InsideAt 5315 slice31xr4 :=
  InsideAt.right (d:=part31z84) (e:=slice31xr4) slice31xa3 (by decide +kernel)
theorem page5315 : InsideAt 5315 part31z112 := InsideAt.left (d:=part31z112) (e:=slice31xr5) slice31xa4
theorem slice31xa5 : InsideAt 5343 slice31xr5 :=
  InsideAt.right (d:=part31z112) (e:=slice31xr5) slice31xa4 (by decide +kernel)
theorem page5343 : InsideAt 5343 part31z140 := InsideAt.left (d:=part31z140) (e:=slice31xr6) slice31xa5
theorem slice31xa6 : InsideAt 5371 slice31xr6 :=
  InsideAt.right (d:=part31z140) (e:=slice31xr6) slice31xa5 (by decide +kernel)
theorem page5371 : InsideAt 5371 part31z168 := InsideAt.left (d:=part31z168) (e:=slice31xr7) slice31xa6
theorem slice31xa7 : InsideAt 5399 slice31xr7 :=
  InsideAt.right (d:=part31z168) (e:=slice31xr7) slice31xa6 (by decide +kernel)
theorem page5399 : InsideAt 5399 part31z196 := InsideAt.left (d:=part31z196) (e:=slice31xr8) slice31xa7
theorem slice31xa8 : InsideAt 5427 slice31xr8 :=
  InsideAt.right (d:=part31z196) (e:=slice31xr8) slice31xa7 (by decide +kernel)
theorem page5427 : InsideAt 5427 part31z224 := InsideAt.left (d:=part31z224) (e:=slice31xr9) slice31xa8
theorem slice31xa9 : InsideAt 5455 slice31xr9 :=
  InsideAt.right (d:=part31z224) (e:=slice31xr9) slice31xa8 (by decide +kernel)
theorem page5455 : InsideAt 5455 part31z252 := InsideAt.left (d:=part31z252) (e:=slice31xr10) slice31xa9
theorem slice31xa10 : InsideAt 5483 slice31xr10 :=
  InsideAt.right (d:=part31z252) (e:=slice31xr10) slice31xa9 (by decide +kernel)
theorem page5483 : InsideAt 5483 part31z280 := InsideAt.left (d:=part31z280) (e:=slice31xr11) slice31xa10
theorem slice31xa11 : InsideAt 5511 slice31xr11 :=
  InsideAt.right (d:=part31z280) (e:=slice31xr11) slice31xa10 (by decide +kernel)
theorem page5511 : InsideAt 5511 part31z308 := InsideAt.left (d:=part31z308) (e:=slice31xr12) slice31xa11
theorem slice31xa12 : InsideAt 5539 slice31xr12 :=
  InsideAt.right (d:=part31z308) (e:=slice31xr12) slice31xa11 (by decide +kernel)
theorem page5539 : InsideAt 5539 part31z336 := InsideAt.left (d:=part31z336) (e:=slice31xr13) slice31xa12
theorem slice31xa13 : InsideAt 5567 slice31xr13 :=
  InsideAt.right (d:=part31z336) (e:=slice31xr13) slice31xa12 (by decide +kernel)
theorem page5567 : InsideAt 5567 part31z364 := slice31xa13
def slice32xr12 : Delivery := part32z336
def slice32xr11 : Delivery := part32z308 ++ slice32xr12
def slice32xr10 : Delivery := part32z280 ++ slice32xr11
def slice32xr9 : Delivery := part32z252 ++ slice32xr10
def slice32xr8 : Delivery := part32z224 ++ slice32xr9
def slice32xr7 : Delivery := part32z196 ++ slice32xr8
def slice32xr6 : Delivery := part32z168 ++ slice32xr7
def slice32xr5 : Delivery := part32z140 ++ slice32xr6
def slice32xr4 : Delivery := part32z112 ++ slice32xr5
def slice32xr3 : Delivery := part32z84 ++ slice32xr4
def slice32xr2 : Delivery := part32z56 ++ slice32xr3
def slice32xr1 : Delivery := part32z28 ++ slice32xr2
def slice32xr0 : Delivery := part32z0 ++ slice32xr1
theorem slice32xa0 : InsideAt 5568 slice32xr0 := by
  have h := package5568
  simp only [parcels32,List.append_assoc] at h
  exact h
theorem page5568 : InsideAt 5568 part32z0 := InsideAt.left (d:=part32z0) (e:=slice32xr1) slice32xa0
theorem slice32xa1 : InsideAt 5596 slice32xr1 :=
  InsideAt.right (d:=part32z0) (e:=slice32xr1) slice32xa0 (by decide +kernel)
theorem page5596 : InsideAt 5596 part32z28 := InsideAt.left (d:=part32z28) (e:=slice32xr2) slice32xa1
theorem slice32xa2 : InsideAt 5624 slice32xr2 :=
  InsideAt.right (d:=part32z28) (e:=slice32xr2) slice32xa1 (by decide +kernel)
theorem page5624 : InsideAt 5624 part32z56 := InsideAt.left (d:=part32z56) (e:=slice32xr3) slice32xa2
theorem slice32xa3 : InsideAt 5652 slice32xr3 :=
  InsideAt.right (d:=part32z56) (e:=slice32xr3) slice32xa2 (by decide +kernel)
theorem page5652 : InsideAt 5652 part32z84 := InsideAt.left (d:=part32z84) (e:=slice32xr4) slice32xa3
theorem slice32xa4 : InsideAt 5680 slice32xr4 :=
  InsideAt.right (d:=part32z84) (e:=slice32xr4) slice32xa3 (by decide +kernel)
theorem page5680 : InsideAt 5680 part32z112 := InsideAt.left (d:=part32z112) (e:=slice32xr5) slice32xa4
theorem slice32xa5 : InsideAt 5708 slice32xr5 :=
  InsideAt.right (d:=part32z112) (e:=slice32xr5) slice32xa4 (by decide +kernel)
theorem page5708 : InsideAt 5708 part32z140 := InsideAt.left (d:=part32z140) (e:=slice32xr6) slice32xa5
theorem slice32xa6 : InsideAt 5736 slice32xr6 :=
  InsideAt.right (d:=part32z140) (e:=slice32xr6) slice32xa5 (by decide +kernel)
theorem page5736 : InsideAt 5736 part32z168 := InsideAt.left (d:=part32z168) (e:=slice32xr7) slice32xa6
theorem slice32xa7 : InsideAt 5764 slice32xr7 :=
  InsideAt.right (d:=part32z168) (e:=slice32xr7) slice32xa6 (by decide +kernel)
theorem page5764 : InsideAt 5764 part32z196 := InsideAt.left (d:=part32z196) (e:=slice32xr8) slice32xa7
theorem slice32xa8 : InsideAt 5792 slice32xr8 :=
  InsideAt.right (d:=part32z196) (e:=slice32xr8) slice32xa7 (by decide +kernel)
theorem page5792 : InsideAt 5792 part32z224 := InsideAt.left (d:=part32z224) (e:=slice32xr9) slice32xa8
theorem slice32xa9 : InsideAt 5820 slice32xr9 :=
  InsideAt.right (d:=part32z224) (e:=slice32xr9) slice32xa8 (by decide +kernel)
theorem page5820 : InsideAt 5820 part32z252 := InsideAt.left (d:=part32z252) (e:=slice32xr10) slice32xa9
theorem slice32xa10 : InsideAt 5848 slice32xr10 :=
  InsideAt.right (d:=part32z252) (e:=slice32xr10) slice32xa9 (by decide +kernel)
theorem page5848 : InsideAt 5848 part32z280 := InsideAt.left (d:=part32z280) (e:=slice32xr11) slice32xa10
theorem slice32xa11 : InsideAt 5876 slice32xr11 :=
  InsideAt.right (d:=part32z280) (e:=slice32xr11) slice32xa10 (by decide +kernel)
theorem page5876 : InsideAt 5876 part32z308 := InsideAt.left (d:=part32z308) (e:=slice32xr12) slice32xa11
theorem slice32xa12 : InsideAt 5904 slice32xr12 :=
  InsideAt.right (d:=part32z308) (e:=slice32xr12) slice32xa11 (by decide +kernel)
theorem page5904 : InsideAt 5904 part32z336 := slice32xa12
def slice33xr5 : Delivery := part33z140
def slice33xr4 : Delivery := part33z112 ++ slice33xr5
def slice33xr3 : Delivery := part33z84 ++ slice33xr4
def slice33xr2 : Delivery := part33z56 ++ slice33xr3
def slice33xr1 : Delivery := part33z28 ++ slice33xr2
def slice33xr0 : Delivery := part33z0 ++ slice33xr1
theorem slice33xa0 : InsideAt 5915 slice33xr0 := by
  have h := package5915
  simp only [parcels33,List.append_assoc] at h
  exact h
theorem page5915 : InsideAt 5915 part33z0 := InsideAt.left (d:=part33z0) (e:=slice33xr1) slice33xa0
theorem slice33xa1 : InsideAt 5943 slice33xr1 :=
  InsideAt.right (d:=part33z0) (e:=slice33xr1) slice33xa0 (by decide +kernel)
theorem page5943 : InsideAt 5943 part33z28 := InsideAt.left (d:=part33z28) (e:=slice33xr2) slice33xa1
theorem slice33xa2 : InsideAt 5971 slice33xr2 :=
  InsideAt.right (d:=part33z28) (e:=slice33xr2) slice33xa1 (by decide +kernel)
theorem page5971 : InsideAt 5971 part33z56 := InsideAt.left (d:=part33z56) (e:=slice33xr3) slice33xa2
theorem slice33xa3 : InsideAt 5999 slice33xr3 :=
  InsideAt.right (d:=part33z56) (e:=slice33xr3) slice33xa2 (by decide +kernel)
theorem page5999 : InsideAt 5999 part33z84 := InsideAt.left (d:=part33z84) (e:=slice33xr4) slice33xa3
theorem slice33xa4 : InsideAt 6027 slice33xr4 :=
  InsideAt.right (d:=part33z84) (e:=slice33xr4) slice33xa3 (by decide +kernel)
theorem page6027 : InsideAt 6027 part33z112 := InsideAt.left (d:=part33z112) (e:=slice33xr5) slice33xa4
theorem slice33xa5 : InsideAt 6055 slice33xr5 :=
  InsideAt.right (d:=part33z112) (e:=slice33xr5) slice33xa4 (by decide +kernel)
theorem page6055 : InsideAt 6055 part33z140 := slice33xa5
def slice34xr2 : Delivery := part34z56
def slice34xr1 : Delivery := part34z28 ++ slice34xr2
def slice34xr0 : Delivery := part34z0 ++ slice34xr1
theorem slice34xa0 : InsideAt 6060 slice34xr0 := by
  have h := package6060
  simp only [parcels34,List.append_assoc] at h
  exact h
theorem page6060 : InsideAt 6060 part34z0 := InsideAt.left (d:=part34z0) (e:=slice34xr1) slice34xa0
theorem slice34xa1 : InsideAt 6088 slice34xr1 :=
  InsideAt.right (d:=part34z0) (e:=slice34xr1) slice34xa0 (by decide +kernel)
theorem page6088 : InsideAt 6088 part34z28 := InsideAt.left (d:=part34z28) (e:=slice34xr2) slice34xa1
theorem slice34xa2 : InsideAt 6116 slice34xr2 :=
  InsideAt.right (d:=part34z28) (e:=slice34xr2) slice34xa1 (by decide +kernel)
theorem page6116 : InsideAt 6116 part34z56 := slice34xa2
def slice35xr0 : Delivery := part35z0
theorem slice35xa0 : InsideAt 6117 slice35xr0 := by
  have h := package6117
  exact h
theorem page6117 : InsideAt 6117 part35z0 := slice35xa0
def slice36xr0 : Delivery := part36z0
theorem slice36xa0 : InsideAt 6139 slice36xr0 := by
  have h := package6139
  exact h
theorem page6139 : InsideAt 6139 part36z0 := slice36xa0
def slice37xr0 : Delivery := part37z0
theorem slice37xa0 : InsideAt 6141 slice37xr0 := by
  have h := package6141
  exact h
theorem page6141 : InsideAt 6141 part37z0 := slice37xa0

end OnlineRTSP.Deterministic.Columns.Dispatch
