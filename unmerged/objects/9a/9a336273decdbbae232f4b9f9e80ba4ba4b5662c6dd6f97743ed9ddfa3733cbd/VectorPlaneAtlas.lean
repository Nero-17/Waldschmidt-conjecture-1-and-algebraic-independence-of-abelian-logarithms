import Q484.HeightFull.VectorOpenTower
import Q484.HeightFull.VectorOriginCover
import Q484.HeightFull.VectorOpenBasic
import Q484.HeightFull.VectorOpenRatio
import Q484.HeightFull.VectorOpenTransition
import Q484.HeightFull.VectorOpenAtlas

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option quotPrecheck false
set_option maxHeartbeats 300000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency true
variable {K F : Type} [Field K] [Field F] [Algebra K F] {A : AbelianVariety K}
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
theorem vectorPlaneAtlas (cover : Z ⊔ O = ⊤) (hv : IsAffineOpen V) (hV : V ≤ O)
    (t : schemePoints E.total U₀) (r : schemePoints E.total V₀)
    (ht : t.toMul ≫ E.projection = vectorOpenMap A Z)
    (hr : r.toMul ≫ E.projection = vectorOpenMap A V)
    (j : Γ((W₀).left, ⊤) →+* F) (hj : Function.Injective j)
    (const : ∀ k : K, j (baseConstant W₀ k) = algebraMap K F k) (a₄ a₆ : K) :
    letI : Algebra K Γ((O).toScheme,⊤) := vectorOpenAlgebra Y₀
    let s : Γ((O).toScheme,⊤) := -(O).topIso.inv (hyperplaneEq e 1 0)
    let w : Γ((O).toScheme,⊤) := -(O).topIso.inv (hyperplaneEq e 1 2)
    let h := 1 - algebraMap K Γ((O).toScheme,⊤) a₄ * s * w - algebraMap K Γ((O).toScheme,⊤) a₆ * w^2
    V = (O).ι ''ᵁ ((O).toScheme.basicOpen h) →
    w*h = s^3 →
    Algebra.adjoin K ({s,w} : Set Γ((O).toScheme,⊤)) = ⊤ →
    ∃ (D : Fin E.degree → Γ((W₀).left, ⊤)) (v : Fin E.degree → Γ((U₀).left, ⊤))
      (g : Fin E.degree → Γ((V₀).left, ⊤)) (c : Fin E.degree → K),
      restrictPoints E.total α₀ t - restrictPoints E.total β₀ r = E.kernel W₀ D ∧ c ≠ 0 ∧
      ∀ i, (D i - (α₀).left.appTop (v i) - (β₀).left.appTop (g i)) *
        (β₀).left.appTop ((vectorOpenLE A hV).left.appTop s) =
        baseConstant W₀ (c i) := by
  letI : Algebra K Γ((O).toScheme,⊤) := vectorOpenAlgebra Y₀
  intro s w h eV eqw gen
  have ho := hyperplane_affine e 1
  letI := vectorOpenAlgebra Y₀
  letI := vectorOpenAlgebra V₀
  letI := (vectorOpenLE A hV).left.appTop.hom.toAlgebra
  obtain ⟨tower,loc,cv⟩ := vectorOpenTower A O V hV ho h eV
  have ratio := vectorOpenRatio e 1 2
  have cov : Z ⊔ V = ⊤ := by
    rw [eV]
    exact vectorOriginCover Z O s w h (algebraMap K Γ((O).toScheme,⊤) a₄) (algebraMap K Γ((O).toScheme,⊤) a₆) rfl ratio cover
  have basic := vectorOpenBasic Z V O hV s w h eV ratio eqw
  obtain ⟨hx,hy⟩ := vectorOpenTransition e V hV
  exact vectorOpenAtlas (R := Γ((Y₀).left,⊤)) E univ d Z V cov hv t r ht hr s w h a₄ a₆ rfl eqw gen basic
    j hj const cv ((Z).topIso.inv (hyperplaneEq e 2 0))
    (-(Z).topIso.inv (hyperplaneEq e 2 1)) hx hy

#print axioms vectorPlaneAtlas
end Q484.HeightFull






