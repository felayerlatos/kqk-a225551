import OXRays
open KCentral (Pt)
namespace KQKLab.Inner

/- Six successive sets of possible states. These are candidates, not trusted input.
The kernel checks every king step and all sliding moves including the tails. -/
set_option maxHeartbeats 30000000
set_option maxRecDepth 32768

def level2 : Level := [
  ⟨(2,1), (-2,-1), [(-5,-4)], none⟩]

def level3 : Level := [
  ⟨(1,1), (-1,-3), [(-4,-5)], some []⟩,
  ⟨(1,2), (-1,-2), [(-8,-1),(-4,-1)], some [(2,0)]⟩,
  ⟨(2,0), (-2,0), [(-10,2),(-5,2),(-5,6)], none⟩,
  ⟨(2,1), (-2,1), [(-5,-3)], some [(0,-2)]⟩,
  ⟨(2,1), (0,-3), [(-4,-5)], some []⟩,
  ⟨(2,2), (-2,-2), [(-7,-5),(-6,-5),(-6,-4),(-5,-6),(-5,-4),(-5,-3),(-5,3),(-5,6),(-4,-5),(-2,-8),(-2,-5),(-1,-9),(-1,-5),(1,-11),(1,-5),(3,-5),(4,-5),(6,-5)], none⟩]

def level4 : Level := [
  ⟨(0,4), (-2,-2), [(-8,-2),(-4,-2)], none⟩,
  ⟨(2,3), (0,-3), [(-5,-6),(-4,-5),(5,-6)], some []⟩,
  ⟨(3,-1), (-3,1), [(-1,3)], some []⟩,
  ⟨(3,0), (-3,0), [(-1,-8),(-1,6),(-1,7),(-1,11),(-1,12)], some []⟩,
  ⟨(3,1), (-3,-1), [(-1,-4)], some []⟩,
  ⟨(3,2), (-3,0), [(-6,-5),(-5,-4),(3,-4)], some []⟩,
  ⟨(4,1), (-2,-1), [(-2,-8),(-2,-4)], none⟩]

def level5 : Level := [
  ⟨(-1,4), (-1,-2), [(-8,-1),(-7,-1),(-6,-1),(-4,-1)], some [(2,0)]⟩,
  ⟨(1,4), (1,-2), [(-4,-6),(-3,-5)], some [(-2,0)]⟩,
  ⟨(3,4), (-1,-2), [(4,-6)], some [(2,0)]⟩,
  ⟨(4,-3), (-2,1), [(-1,4)], some [(0,-2)]⟩,
  ⟨(4,-2), (-2,2), [(-1,4)], some []⟩,
  ⟨(4,-1), (-2,1), [(-1,-7),(-1,7),(-1,8),(-1,12),(-1,13)], some [(0,-2)]⟩,
  ⟨(4,0), (-2,-2), [(-1,-9),(-1,5),(-1,6),(-1,10),(-1,11)], some []⟩,
  ⟨(4,0), (-2,0), [(-11,2),(-7,2),(3,2),(7,2)], none⟩,
  ⟨(4,0), (-2,2), [(-1,-7),(-1,7),(-1,8),(-1,12),(-1,13)], some []⟩,
  ⟨(4,1), (-2,1), [(-6,-4),(-5,-3),(-2,-7)], some [(0,-2)]⟩,
  ⟨(4,2), (-2,-2), [(-10,-9),(-6,-5),(-4,-3),(-1,-10),(-1,-9),(-1,-8),(-1,-6),(-1,-5),(-1,-4),(3,-4),(4,-5),(8,-9)], some []⟩,
  ⟨(4,3), (-2,-1), [(-1,-5),(3,-5)], some [(0,2)]⟩]

def level6 : Level := [
  ⟨(5,-1), (-3,1), [(-1,-8),(-1,3),(-1,6),(-1,10),(-1,14)], some []⟩,
  ⟨(5,1), (-3,-1), [(-1,-6)], some []⟩,
  ⟨(6,-2), (-2,2), [(-2,4)], none⟩,
  ⟨(6,2), (-2,-2), [(-2,-10),(-2,-9),(-2,-8),(-2,-6),(-2,-5),(-2,-4)], none⟩]

def level7 : Level := [
  ⟨(6,-3), (-2,1), [(-1,-7),(-1,4),(-1,7),(-1,11),(-1,15)], some [(0,-2)]⟩,
  ⟨(6,-2), (-2,2), [(-1,-7),(-1,4),(-1,7),(-1,11),(-1,15)], some []⟩,
  ⟨(6,-1), (-2,-1), [(-1,-5)], some [(0,2)]⟩,
  ⟨(6,-1), (-2,1), [(-1,4)], some [(0,-2)]⟩,
  ⟨(6,-1), (-2,3), [(-1,-7),(-1,7),(-1,11),(-1,15)], some []⟩,
  ⟨(6,1), (-2,-1), [(-1,-10),(-1,-9),(-1,-8),(-1,-7),(-1,-6),(-1,-5),(-1,-4)], some [(0,2)]⟩,
  ⟨(6,1), (-2,1), [(-1,-5)], some [(0,-2)]⟩,
  ⟨(6,2), (-2,-2), [(-1,-7)], some []⟩]

theorem stage2 : level2.all (inspectBand 2 level3) = true := by decide +kernel
theorem stage3 : level3.all (inspectBand 3 level4) = true := by decide +kernel
theorem stage4 : level4.all (inspectBand 4 level5) = true := by decide +kernel
theorem stage5 : level5.all (inspectBand 5 level6) = true := by decide +kernel
theorem stage6 : level6.all (inspectBand 6 level7) = true := by decide +kernel
theorem stage7 : level7.all (inspectBand 7 []) = true := by decide +kernel

def stages : List Level := [level2,level3,level4,level5,level6,level7]
theorem treeTest : verifyTree 2 stages=true := by
  exact Bool.and_eq_true_iff.mpr ⟨stage2,Bool.and_eq_true_iff.mpr ⟨stage3,
    Bool.and_eq_true_iff.mpr ⟨stage4,Bool.and_eq_true_iff.mpr ⟨stage5,
    Bool.and_eq_true_iff.mpr ⟨stage6,Bool.and_eq_true_iff.mpr ⟨stage7,rfl⟩⟩⟩⟩⟩⟩

#print axioms treeTest
end KQKLab.Inner
