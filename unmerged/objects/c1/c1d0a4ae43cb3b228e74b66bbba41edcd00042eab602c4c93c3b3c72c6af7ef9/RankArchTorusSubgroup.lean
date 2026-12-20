import Q484.HeightFull.OrbitBaseJetGrid
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal
noncomputable section
variable {G I : Type} [AddCommGroup G] [LinearOrder I] {N n : ℕ}
    (H : AddSubgroup G) (hT : killedBy N G ≤ H)

def rankArchTorusRestriction : killedBy N H ≃+ killedBy N G where
  toFun a := ⟨a.val.val, congrArg (fun u : H => u.val) (show N • a.val = 0 from a.property)⟩
  invFun a := ⟨⟨a.val,hT a.property⟩, Subtype.ext (show N • a.val = 0 from a.property)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable (basis : killedBy N G ≃+ TorsionCoords I N)
include hT in
def rankArchTorusBasis : killedBy N H ≃+ TorsionCoords I N :=
  (rankArchTorusRestriction H hT).trans basis

include hT in
theorem rankArchTorusBasis_symm (a : TorsionCoords I N) :
    ((rankArchTorusBasis H hT basis).symm a).val.val = (basis.symm a).val := rfl

include hT in
theorem rankArchTorusSubgroupOrbit [NeZero N] {Q : G} (hq : Q ∈ H)
    (x : Col I (PairIndex I) → ZMod N) :
    (orbitMarkedPoint (⟨Q,hq⟩ : H) (rankArchTorusBasis H hT basis) x).val =
      orbitMarkedPoint Q basis x := rfl

theorem rankArchTorusLift {R Q : G} (hr : R ∈ H) (hq : Q ∈ H) (eq : N • Q = n • R) :
    N • (⟨Q,hq⟩ : H) = n • (⟨R,hr⟩ : H) := Subtype.ext eq

include hT in
theorem rankArchTorusSubgroup [NeZero N] {R Q : G} (hr : R ∈ H) (hq : Q ∈ H)
    (eq : N • Q = n • R) :
    ∃ basis' : killedBy N H ≃+ TorsionCoords I N,
      N • (⟨Q,hq⟩ : H) = n • (⟨R,hr⟩ : H) ∧
      (∀ a, (basis'.symm a).val.val = (basis.symm a).val) ∧
      ∀ x, (orbitMarkedPoint (⟨Q,hq⟩ : H) basis' x).val = orbitMarkedPoint Q basis x :=
  ⟨rankArchTorusBasis H hT basis,rankArchTorusLift H hr hq eq,
    rankArchTorusBasis_symm H hT basis,rankArchTorusSubgroupOrbit H hT basis hq⟩

#print axioms rankArchTorusSubgroup
end
end Q484.HeightGrid
