import Q484.HeightFull.VectorCubicRankData
import Q484.HeightFull.VectorFiberGlue
import Q484.HeightFull.VectorFiberDefect

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option quotPrecheck false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
variable {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) (univ : E.universal)
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (V : A.variety.left.Opens)
local notation "O" => (e ⁻¹ᵁ U K 1)
local notation "Z" => (e ⁻¹ᵁ U K 2)
local notation "Y₀" => (vectorOpen A O)
include univ in
theorem vectorCubicDegreeUpper (cover : Z ⊔ O = ⊤)
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (a₄ a₆ : K) :
    letI : Algebra K Γ((O).toScheme,⊤) := vectorOpenAlgebra Y₀
    let s : Γ((O).toScheme,⊤) := -(O).topIso.inv (hyperplaneEq e 1 0)
    let w : Γ((O).toScheme,⊤) := -(O).topIso.inv (hyperplaneEq e 1 2)
    let h := 1 - algebraMap K Γ((O).toScheme,⊤) a₄ * s * w - algebraMap K Γ((O).toScheme,⊤) a₆ * w^2
    V = (O).ι ''ᵁ ((O).toScheme.basicOpen h) →
    w*h = s^3 →
    E.degree ≤ 1 := by
  letI : Algebra K Γ((O).toScheme,⊤) := vectorOpenAlgebra Y₀
  intro s w h eV eqw
  by_cases hn : E.degree = 0
  · rw [hn]; exact Nat.zero_le _
  obtain ⟨cov,c,j,x,y,z,hx,hy,hz,hfix⟩ := vectorCubicRankData E univ
    e V ⟨0,Nat.pos_of_ne_zero hn⟩ cover he a₄ a₆ eV eqw
  obtain ⟨f,hf,hL⟩ := vectorFiberGlue E (vectorFiberRank E c j)
    (vectorFiberRankNat E c j) Z V cov x y hx hy z hz hfix
  obtain ⟨g,hg,hp,act⟩ := vectorFiberDefect E (vectorFiberRank E c j) f hf hL
  letI := hg
  exact vectorFiberRankBound E c j univ g hp act

#print axioms vectorCubicDegreeUpper
end Q484.HeightFull
