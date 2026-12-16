import Completeness
namespace Industrial

def single50 (y : Int) : Site := ⟨y, [
  ⟨1944,2665,0⟩,⟨3052,3930,1⟩,⟨4160,5195,2⟩]⟩

def full50 (y : Int) : Site := ⟨y,(single50 y).bands ++ [⟨5269,6460,3⟩]⟩

def full40 (y : Int) : Site := ⟨y, [
  ⟨1926,2683,0⟩,⟨3025,3956,1⟩,⟨4125,5230,2⟩,⟨5225,6504,3⟩]⟩

theorem recover_multi :
    classify true ([2200,3500,4800,5700].map full50) 3 = .report [0,1,2,3] := by decide

theorem reject_overload :
    classify true ([2200,3500,4800,5700].map full50) 2 = .outside := by decide

theorem reject_double :
    classify true [single50 5700] 1 = .outside := by decide

theorem ambiguous_edge :
    classify true [full40 5225] 1 = .ambiguous := by decide

theorem guard_failed :
    classify false [full50 2500] 1 = .invalid := by decide

theorem reject_off_grid :
    classify true [full50 3000] 1 = .outside := by decide

theorem cap_resolves :
    classify true [⟨10,[⟨0,10,0⟩,⟨10,20,1⟩]⟩,full50 3500] 1 =
      .report [0,1] := by decide
end Industrial
