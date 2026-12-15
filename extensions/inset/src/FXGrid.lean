import FXData
import PXRemote
/-! The kernel checks alternation, the two-turn exit, the first low promotion and all cold landings. -/
open OMA.S_oeis_a225551 OMA.S_oeis_a225551.Shared
open KCentral (Pt Far sm)
open KQKLab.Local KQKLab.Tile KQKLab.Launch
namespace KQKLab.Crest
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

private def checkK (u : Pt) : Bool := queens.all (inspect sheets u)
private theorem extend {u : Pt} {us : List Pt}
    (h : checkK u = true) (tail : us.all checkK = true) :
    (u::us).all checkK = true := by simp only [List.all_cons,h,tail,Bool.and_self]

private theorem r0 : checkK (-5,-5) = true := by decide +kernel
private theorem r1 : checkK (-5,-4) = true := by decide +kernel
private theorem r2 : checkK (-5,-3) = true := by decide +kernel
private theorem r3 : checkK (-5,-2) = true := by decide +kernel
private theorem r4 : checkK (-5,-1) = true := by decide +kernel
private theorem r5 : checkK (-5,0) = true := by decide +kernel
private theorem r6 : checkK (-5,1) = true := by decide +kernel
private theorem r7 : checkK (-5,2) = true := by decide +kernel
private theorem r8 : checkK (-5,3) = true := by decide +kernel
private theorem r9 : checkK (-5,4) = true := by decide +kernel
private theorem r10 : checkK (-5,5) = true := by decide +kernel
private theorem r11 : checkK (-4,-5) = true := by decide +kernel
private theorem r12 : checkK (-4,-4) = true := by decide +kernel
private theorem r13 : checkK (-4,-3) = true := by decide +kernel
private theorem r14 : checkK (-4,-2) = true := by decide +kernel
private theorem r15 : checkK (-4,-1) = true := by decide +kernel
private theorem r16 : checkK (-4,0) = true := by decide +kernel
private theorem r17 : checkK (-4,1) = true := by decide +kernel
private theorem r18 : checkK (-4,2) = true := by decide +kernel
private theorem r19 : checkK (-4,3) = true := by decide +kernel
private theorem r20 : checkK (-4,4) = true := by decide +kernel
private theorem r21 : checkK (-4,5) = true := by decide +kernel
private theorem r22 : checkK (-3,-5) = true := by decide +kernel
private theorem r23 : checkK (-3,-4) = true := by decide +kernel
private theorem r24 : checkK (-3,-3) = true := by decide +kernel
private theorem r25 : checkK (-3,-2) = true := by decide +kernel
private theorem r26 : checkK (-3,-1) = true := by decide +kernel
private theorem r27 : checkK (-3,0) = true := by decide +kernel
private theorem r28 : checkK (-3,1) = true := by decide +kernel
private theorem r29 : checkK (-3,2) = true := by decide +kernel
private theorem r30 : checkK (-3,3) = true := by decide +kernel
private theorem r31 : checkK (-3,4) = true := by decide +kernel
private theorem r32 : checkK (-3,5) = true := by decide +kernel
private theorem r33 : checkK (-2,-5) = true := by decide +kernel
private theorem r34 : checkK (-2,-4) = true := by decide +kernel
private theorem r35 : checkK (-2,-3) = true := by decide +kernel
private theorem r36 : checkK (-2,-2) = true := by decide +kernel
private theorem r37 : checkK (-2,-1) = true := by decide +kernel
private theorem r38 : checkK (-2,0) = true := by decide +kernel
private theorem r39 : checkK (-2,1) = true := by decide +kernel
private theorem r40 : checkK (-2,2) = true := by decide +kernel
private theorem r41 : checkK (-2,3) = true := by decide +kernel
private theorem r42 : checkK (-2,4) = true := by decide +kernel
private theorem r43 : checkK (-2,5) = true := by decide +kernel
private theorem r44 : checkK (-1,-5) = true := by decide +kernel
private theorem r45 : checkK (-1,-4) = true := by decide +kernel
private theorem r46 : checkK (-1,-3) = true := by decide +kernel
private theorem r47 : checkK (-1,-2) = true := by decide +kernel
private theorem r48 : checkK (-1,2) = true := by decide +kernel
private theorem r49 : checkK (-1,3) = true := by decide +kernel
private theorem r50 : checkK (-1,4) = true := by decide +kernel
private theorem r51 : checkK (-1,5) = true := by decide +kernel
private theorem r52 : checkK (0,-5) = true := by decide +kernel
private theorem r53 : checkK (0,-4) = true := by decide +kernel
private theorem r54 : checkK (0,-3) = true := by decide +kernel
private theorem r55 : checkK (0,-2) = true := by decide +kernel
private theorem r56 : checkK (0,2) = true := by decide +kernel
private theorem r57 : checkK (0,3) = true := by decide +kernel
private theorem r58 : checkK (0,4) = true := by decide +kernel
private theorem r59 : checkK (0,5) = true := by decide +kernel
private theorem r60 : checkK (1,-5) = true := by decide +kernel
private theorem r61 : checkK (1,-4) = true := by decide +kernel
private theorem r62 : checkK (1,-3) = true := by decide +kernel
private theorem r63 : checkK (1,-2) = true := by decide +kernel
private theorem r64 : checkK (1,2) = true := by decide +kernel
private theorem r65 : checkK (1,3) = true := by decide +kernel
private theorem r66 : checkK (1,4) = true := by decide +kernel
private theorem r67 : checkK (1,5) = true := by decide +kernel
private theorem r68 : checkK (2,-5) = true := by decide +kernel
private theorem r69 : checkK (2,-4) = true := by decide +kernel
private theorem r70 : checkK (2,-3) = true := by decide +kernel
private theorem r71 : checkK (2,-2) = true := by decide +kernel
private theorem r72 : checkK (2,-1) = true := by decide +kernel
private theorem r73 : checkK (2,0) = true := by decide +kernel
private theorem r74 : checkK (2,1) = true := by decide +kernel
private theorem r75 : checkK (2,2) = true := by decide +kernel
private theorem r76 : checkK (2,3) = true := by decide +kernel
private theorem r77 : checkK (2,4) = true := by decide +kernel
private theorem r78 : checkK (2,5) = true := by decide +kernel
private theorem r79 : checkK (3,-5) = true := by decide +kernel
private theorem r80 : checkK (3,-4) = true := by decide +kernel
private theorem r81 : checkK (3,-3) = true := by decide +kernel
private theorem r82 : checkK (3,-2) = true := by decide +kernel
private theorem r83 : checkK (3,-1) = true := by decide +kernel
private theorem r84 : checkK (3,0) = true := by decide +kernel
private theorem r85 : checkK (3,1) = true := by decide +kernel
private theorem r86 : checkK (3,2) = true := by decide +kernel
private theorem r87 : checkK (3,3) = true := by decide +kernel
private theorem r88 : checkK (3,4) = true := by decide +kernel
private theorem r89 : checkK (3,5) = true := by decide +kernel
private theorem r90 : checkK (4,-5) = true := by decide +kernel
private theorem r91 : checkK (4,-4) = true := by decide +kernel
private theorem r92 : checkK (4,-3) = true := by decide +kernel
private theorem r93 : checkK (4,-2) = true := by decide +kernel
private theorem r94 : checkK (4,-1) = true := by decide +kernel
private theorem r95 : checkK (4,0) = true := by decide +kernel
private theorem r96 : checkK (4,1) = true := by decide +kernel
private theorem r97 : checkK (4,2) = true := by decide +kernel
private theorem r98 : checkK (4,3) = true := by decide +kernel
private theorem r99 : checkK (4,4) = true := by decide +kernel
private theorem r100 : checkK (4,5) = true := by decide +kernel
private theorem r101 : checkK (5,-5) = true := by decide +kernel
private theorem r102 : checkK (5,-4) = true := by decide +kernel
private theorem r103 : checkK (5,-3) = true := by decide +kernel
private theorem r104 : checkK (5,-2) = true := by decide +kernel
private theorem r105 : checkK (5,-1) = true := by decide +kernel
private theorem r106 : checkK (5,0) = true := by decide +kernel
private theorem r107 : checkK (5,1) = true := by decide +kernel
private theorem r108 : checkK (5,2) = true := by decide +kernel
private theorem r109 : checkK (5,3) = true := by decide +kernel
private theorem r110 : checkK (5,4) = true := by decide +kernel
private theorem r111 : checkK (5,5) = true := by decide +kernel

private def checklist : List Pt := [(-5,-5),(-5,-4),(-5,-3),(-5,-2),(-5,-1),(-5,0),(-5,1),
  (-5,2),(-5,3),(-5,4),(-5,5),(-4,-5),(-4,-4),(-4,-3),(-4,-2),
  (-4,-1),(-4,0),(-4,1),(-4,2),(-4,3),(-4,4),(-4,5),(-3,-5),
  (-3,-4),(-3,-3),(-3,-2),(-3,-1),(-3,0),(-3,1),(-3,2),(-3,3),
  (-3,4),(-3,5),(-2,-5),(-2,-4),(-2,-3),(-2,-2),(-2,-1),(-2,0),
  (-2,1),(-2,2),(-2,3),(-2,4),(-2,5),(-1,-5),(-1,-4),(-1,-3),
  (-1,-2),(-1,2),(-1,3),(-1,4),(-1,5),(0,-5),(0,-4),(0,-3),
  (0,-2),(0,2),(0,3),(0,4),(0,5),(1,-5),(1,-4),(1,-3),
  (1,-2),(1,2),(1,3),(1,4),(1,5),(2,-5),(2,-4),(2,-3),
  (2,-2),(2,-1),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),
  (3,-5),(3,-4),(3,-3),(3,-2),(3,-1),(3,0),(3,1),(3,2),
  (3,3),(3,4),(3,5),(4,-5),(4,-4),(4,-3),(4,-2),(4,-1),
  (4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,-5),(5,-4),
  (5,-3),(5,-2),(5,-1),(5,0),(5,1),(5,2),(5,3),(5,4),
  (5,5)]
private theorem complete : (region 5).filter (fun u => wide u O) = checklist := by decide +kernel
private theorem rows : checklist.all checkK = true := by
  refine extend r0 ?_
  refine extend r1 ?_
  refine extend r2 ?_
  refine extend r3 ?_
  refine extend r4 ?_
  refine extend r5 ?_
  refine extend r6 ?_
  refine extend r7 ?_
  refine extend r8 ?_
  refine extend r9 ?_
  refine extend r10 ?_
  refine extend r11 ?_
  refine extend r12 ?_
  refine extend r13 ?_
  refine extend r14 ?_
  refine extend r15 ?_
  refine extend r16 ?_
  refine extend r17 ?_
  refine extend r18 ?_
  refine extend r19 ?_
  refine extend r20 ?_
  refine extend r21 ?_
  refine extend r22 ?_
  refine extend r23 ?_
  refine extend r24 ?_
  refine extend r25 ?_
  refine extend r26 ?_
  refine extend r27 ?_
  refine extend r28 ?_
  refine extend r29 ?_
  refine extend r30 ?_
  refine extend r31 ?_
  refine extend r32 ?_
  refine extend r33 ?_
  refine extend r34 ?_
  refine extend r35 ?_
  refine extend r36 ?_
  refine extend r37 ?_
  refine extend r38 ?_
  refine extend r39 ?_
  refine extend r40 ?_
  refine extend r41 ?_
  refine extend r42 ?_
  refine extend r43 ?_
  refine extend r44 ?_
  refine extend r45 ?_
  refine extend r46 ?_
  refine extend r47 ?_
  refine extend r48 ?_
  refine extend r49 ?_
  refine extend r50 ?_
  refine extend r51 ?_
  refine extend r52 ?_
  refine extend r53 ?_
  refine extend r54 ?_
  refine extend r55 ?_
  refine extend r56 ?_
  refine extend r57 ?_
  refine extend r58 ?_
  refine extend r59 ?_
  refine extend r60 ?_
  refine extend r61 ?_
  refine extend r62 ?_
  refine extend r63 ?_
  refine extend r64 ?_
  refine extend r65 ?_
  refine extend r66 ?_
  refine extend r67 ?_
  refine extend r68 ?_
  refine extend r69 ?_
  refine extend r70 ?_
  refine extend r71 ?_
  refine extend r72 ?_
  refine extend r73 ?_
  refine extend r74 ?_
  refine extend r75 ?_
  refine extend r76 ?_
  refine extend r77 ?_
  refine extend r78 ?_
  refine extend r79 ?_
  refine extend r80 ?_
  refine extend r81 ?_
  refine extend r82 ?_
  refine extend r83 ?_
  refine extend r84 ?_
  refine extend r85 ?_
  refine extend r86 ?_
  refine extend r87 ?_
  refine extend r88 ?_
  refine extend r89 ?_
  refine extend r90 ?_
  refine extend r91 ?_
  refine extend r92 ?_
  refine extend r93 ?_
  refine extend r94 ?_
  refine extend r95 ?_
  refine extend r96 ?_
  refine extend r97 ?_
  refine extend r98 ?_
  refine extend r99 ?_
  refine extend r100 ?_
  refine extend r101 ?_
  refine extend r102 ?_
  refine extend r103 ?_
  refine extend r104 ?_
  refine extend r105 ?_
  refine extend r106 ?_
  refine extend r107 ?_
  refine extend r108 ?_
  refine extend r109 ?_
  refine extend r110 ?_
  refine extend r111 ?_
  rfl

theorem checked : Grid sheets := by
  intro u h f p hp
  have mem : u ∈ checklist := by
    rw [← complete]
    exact List.mem_filter.mpr ⟨region_ok.mpr h,wide_ok.mpr f⟩
  have a : queens.all (inspect sheets u) = true := List.all_eq_true.mp rows u mem
  exact List.all_eq_true.mp a p hp

#print axioms checked
end KQKLab.Crest
