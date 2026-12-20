import Q484.HeightFull.VectorPlaneAtlas
import Q484.HeightFull.VectorOriginDomain
import Q484.HeightFull.VectorOpenField
import Q484.HeightFull.VectorOriginTopGen

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
variable {K : Type} [Field K]  {A : AbelianVariety K}
    (E : VectorExtension A) (univ : E.universal) (d : Fin E.degree)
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

include univ d in
theorem vectorPlaneModel (cover : Z ⊔ O = ⊤) (he : e ≫ projection (Fin 3) K = A.variety.hom)
    (t : schemePoints E.total U₀) (r : schemePoints E.total V₀)
    (ht : t.toMul ≫ E.projection = vectorOpenMap A Z)
    (hr : r.toMul ≫ E.projection = vectorOpenMap A V)
    (hw : Nonempty (Z ⊓ V : A.variety.left.Opens)) (a₄ a₆ : K) :
    letI : Algebra K Γ((O).toScheme,⊤) := vectorOpenAlgebra Y₀
    let s : Γ((O).toScheme,⊤) := -(O).topIso.inv (hyperplaneEq e 1 0)
    let w : Γ((O).toScheme,⊤) := -(O).topIso.inv (hyperplaneEq e 1 2)
    let h := 1 - algebraMap K Γ((O).toScheme,⊤) a₄ * s * w - algebraMap K Γ((O).toScheme,⊤) a₆ * w^2
    V = (O).ι ''ᵁ ((O).toScheme.basicOpen h) →
    w*h = s^3 →
    ∃ hV : V ≤ O,
    ∃ (D : Fin E.degree → Γ((W₀).left, ⊤)) (v : Fin E.degree → Γ((U₀).left, ⊤))
      (g : Fin E.degree → Γ((V₀).left, ⊤)) (c : Fin E.degree → K),
      restrictPoints E.total α₀ t - restrictPoints E.total β₀ r = E.kernel W₀ D ∧ c ≠ 0 ∧
      ∀ i, (D i - (α₀).left.appTop (v i) - (β₀).left.appTop (g i)) *
        (β₀).left.appTop ((vectorOpenLE A hV).left.appTop s) =
        baseConstant W₀ (c i) := by
  letI : Algebra K Γ((O).toScheme,⊤) := vectorOpenAlgebra Y₀
  intro s w h eV eqw
  have hv : IsAffineOpen V ∧ V ≤ O := by
    rw [eV]
    obtain ⟨aff,le,_⟩ := vectorOriginDomain O (hyperplane_affine e 1) h
    exact ⟨aff,le⟩
  obtain ⟨F,field,alg,j,hj,hc⟩ := vectorOpenField A (Z ⊓ V) hw
  exact ⟨hv.2,vectorPlaneAtlas E univ d e V cover hv.1 hv.2 t r ht hr j hj hc a₄ a₆
    eV eqw (vectorOriginTopGen A e he)⟩

#print axioms vectorPlaneModel
end Q484.HeightFull

