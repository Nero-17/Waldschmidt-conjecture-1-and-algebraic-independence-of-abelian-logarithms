import Q484.HeightFull.VectorPlaneModel
import Q484.HeightFull.VectorOverlapNonempty
import Q484.HeightFull.VectorFiberAdjust
import Q484.Projection.TorsorSection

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
local notation "U₀" => (vectorOpen A Z)
local notation "V₀" => (vectorOpen A V)
local notation "W₀" => (vectorOpen A (Z ⊓ V))
local notation "α₀" => (vectorOpenLE A (inf_le_left (a := Z) (b := V)))
local notation "β₀" => (vectorOpenLE A (inf_le_right (a := Z) (b := V)))

include univ in
theorem vectorCubicRankData (d : Fin E.degree) (cover : Z ⊔ O = ⊤)
    (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (a₄ a₆ : K) :
    letI : Algebra K Γ((O).toScheme,⊤) := vectorOpenAlgebra Y₀
    let s : Γ((O).toScheme,⊤) := -(O).topIso.inv (hyperplaneEq e 1 0)
    let w : Γ((O).toScheme,⊤) := -(O).topIso.inv (hyperplaneEq e 1 2)
    let h := 1 - algebraMap K Γ((O).toScheme,⊤) a₄ * s * w - algebraMap K Γ((O).toScheme,⊤) a₆ * w^2
    V = (O).ι ''ᵁ ((O).toScheme.basicOpen h) →
    w*h = s^3 →
    Z ⊔ V = ⊤ ∧ ∃ (c : Fin E.degree → K) (j : Fin E.degree)
      (x : schemePoints E.total U₀) (y : schemePoints E.total V₀)
      (z : Fin E.degree → Γ((W₀).left,⊤)), x.toMul ≫ E.projection = vectorOpenMap A Z ∧
      y.toMul ≫ E.projection = vectorOpenMap A V ∧
      restrictPoints E.total α₀ x - restrictPoints E.total β₀ y = E.kernel W₀ z ∧
      vectorFiberRank E c j W₀ z = z := by
  letI : Algebra K Γ((O).toScheme,⊤) := vectorOpenAlgebra Y₀
  intro s w h eV eqw
  have cov : Z ⊔ V = ⊤ := by
    rw [eV]
    exact vectorOriginCover Z O s w h (algebraMap K Γ((O).toScheme,⊤) a₄)
      (algebraMap K Γ((O).toScheme,⊤) a₆) rfl (vectorOpenRatio e 1 2) cover
  haveI : IsAffine (U₀).left := hyperplane_affine e 2
  haveI : IsAffine (V₀).left := by
    rw [eV]
    exact (vectorOriginDomain O (hyperplane_affine e 1) h).1
  obtain ⟨t,ht⟩ := Q484.Projection.affineLift E (vectorOpenMap A Z)
  obtain ⟨r,hr⟩ := Q484.Projection.affineLift E (vectorOpenMap A V)
  have hw := vectorOverlapNonempty E univ d Z V cov (Additive.ofMul t) (Additive.ofMul r) ht hr
  obtain ⟨hV,D,v,g,c,hD,hc,hu⟩ := vectorPlaneModel E univ d e V cover he
    (Additive.ofMul t) (Additive.ofMul r) ht hr hw a₄ a₆ eV eqw
  exact ⟨cov,c, vectorFiberAdjust E α₀ β₀ (Additive.ofMul t) (Additive.ofMul r) ht hr D v g c hD hc
    ((β₀).left.appTop ((vectorOpenLE A hV).left.appTop s)) hu⟩

#print axioms vectorCubicRankData
end Q484.HeightFull
