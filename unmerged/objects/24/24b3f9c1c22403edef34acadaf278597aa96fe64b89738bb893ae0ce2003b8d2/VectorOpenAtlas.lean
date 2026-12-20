import Q484.HeightFull.VectorOriginAtlas
import Q484.HeightFull.VectorOpenLocalization
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {A : AbelianVariety K} (E : VectorExtension A) (univ : E.universal) (d : Fin E.degree)
    (U V : A.variety.left.Opens)
local notation "U₀" => vectorOpen A U
local notation "V₀" => vectorOpen A V
local notation "W₀" => vectorOpen A (U ⊓ V)
local notation "α₀" => vectorOpenLE A (inf_le_left (a := U) (b := V))
local notation "β₀" => vectorOpenLE A (inf_le_right (a := U) (b := V))

include univ d in
theorem vectorOpenAtlas (cover : U ⊔ V = ⊤) (hv : IsAffineOpen V)
    (t : schemePoints E.total U₀) (r : schemePoints E.total V₀)
    (ht : t.toMul ≫ E.projection = vectorOpenMap A U)
    (hr : r.toMul ≫ E.projection = vectorOpenMap A V)
    {R : Type} [CommRing R] [Algebra K R]
    [Algebra K Γ((V₀).left, ⊤)] [Algebra R Γ((V₀).left, ⊤)] [IsScalarTower K R Γ((V₀).left, ⊤)]
    (s w h : R) [IsLocalization.Away h Γ((V₀).left, ⊤)]
    (a₄ a₆ : K) (eqh : h = 1 - algebraMap K R a₄ * s * w - algebraMap K R a₆ * w^2)
    (eqw : w*h = s^3) (gen : Algebra.adjoin K ({s,w} : Set R) = ⊤)
    (basic : V.toScheme.basicOpen (algebraMap R Γ((V₀).left, ⊤) s) = V.ι ⁻¹ᵁ U)
    (j : Γ((W₀).left, ⊤) →+* F) (hj : Function.Injective j)
    (const : ∀ k : K, j (baseConstant W₀ k) = algebraMap K F k)
    (cv : ∀ k : K, algebraMap K Γ((V₀).left, ⊤) k = baseConstant V₀ k)
    (x y : Γ((U₀).left, ⊤))
    (hx : (α₀).left.appTop x * (β₀).left.appTop (algebraMap R Γ((V₀).left, ⊤) w) =
      (β₀).left.appTop (algebraMap R Γ((V₀).left, ⊤) s))
    (hy : (α₀).left.appTop y * (β₀).left.appTop (algebraMap R Γ((V₀).left, ⊤) w) = 1) :
    let u := algebraMap R Γ((V₀).left, ⊤) s
    ∃ (D : Fin E.degree → Γ((W₀).left, ⊤)) (v : Fin E.degree → Γ((U₀).left, ⊤))
      (g : Fin E.degree → Γ((V₀).left, ⊤)) (c : Fin E.degree → K),
      restrictPoints E.total α₀ t - restrictPoints E.total β₀ r = E.kernel W₀ D ∧ c ≠ 0 ∧
      ∀ i, (D i - (α₀).left.appTop (v i) - (β₀).left.appTop (g i)) * (β₀).left.appTop u =
        baseConstant W₀ (c i) := by
  letI := (β₀).left.appTop.hom.toAlgebra
  haveI := vectorOpenLocalization A U V hv _ basic
  exact vectorOriginAtlas E univ d (vectorOpenSquare A U V cover) t r ht hr s w h a₄ a₆
    eqh eqw gen (fun _ => rfl) j hj const cv x y hx hy

#print axioms vectorOpenAtlas
end Q484.HeightFull

