import Q484.Geometry.Universal
import Q484.HeightFull.RankArchValueEmbed
import Q484.Height.SchemeFibre
namespace Q484.Height
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.HeightFull
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1800000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ] [Algebra L ℂ] [IsScalarTower K L ℂ]
    {G₀ : Over (Spec (.of K))} [GrpObj G₀] [IsCommMonObj G₀]
    {A : AbelianVariety K} {I : Type} [LinearOrder I] [Fintype I]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "X" => Over.mk (fieldSpecMap K ℂ)

theorem rankArchActualHz
    {T : PairIndex I → Over (Spec (.of K))} [∀ j, GrpObj (T j)] [∀ j, IsCommMonObj (T j)]
    (R₀ : schemePoints G₀ O)
    (p : ∀ j, T j ⟶ A.variety) [∀ j, IsMonHom (p j)]
    (u₀ : G₀ ⟶ (∏ᶜ fun _ : I => A.variety)) (v₀ : G₀ ⟶ (∏ᶜ T))
    (sq : IsPullback u₀ v₀ (fibreBaseArrow I A.variety) (fibreTupleArrow p))
    [∀ i, IsMonHom (u₀ ≫ Pi.π (fun _ : I => A.variety) i)]
    [∀ j, IsMonHom (v₀ ≫ Pi.π T j)]
    {H : Type} [AddCommGroup H] (φ₀ : A.points →+ H)
    {points : I → H}
    (hb : ∀ i, φ₀ (markedGroundMap (u₀ ≫ Pi.π (fun _ : I => A.variety) i) R₀) = points i)
    {C : Type} [AddCommGroup C] (D : SigmaExtension C ℂ) (q : PairIndex I → C)
    (φ : A.pointsOver ℂ →+ C)
    (κ : ∀ j, (mapFieldPoints (L:=ℂ) (p j)).ker ≃+ Additive ℂˣ)
    (s : ∀ j, A.pointsOver ℂ → schemePoints (T j) X)
    (hs : ∀ j (a : A.pointsOver ℂ), mapFieldPoints (p j) (s j a) = a)
    (hμ : ∀ j (a b : A.pointsOver ℂ), κ j ⟨s j a + s j b - s j (a+b), by
      change mapFieldPoints (p j) _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) (q j))
    (exp : ℂ →+ C) (logF : C → ℂ) (lg : H → ℂ)
    (ll : ∀ a, exp (logF a) = a)
    (same : ∀ P, logF (φ (restrictPoints A.variety (fieldPointArrow K ℂ) P)) = lg (φ₀ P)) :
    let embed := fun j => rankArchValueEmbed (L:=L) D (q j) (p j) (κ j) (s j) (hs j) φ (hμ j)
    let y := fun j => embed j (mapFieldPoints (v₀ ≫ Pi.π T j) (restrictPoints G₀ (fieldPointArrow K L) R₀))
    ∀ j, exp (lg (points j.val.1)) = D.projection (q j) (y j) := by
  intro embed y j
  dsimp only [y,embed]
  rw [rankArchValueEmbed_base,← hb,← same,ll]
  apply congrArg φ
  have hp : mapFieldPoints (p j) (mapFieldPoints (v₀ ≫ Pi.π T j)
      (restrictPoints G₀ (fieldPointArrow K L) R₀)) =
      mapFieldPoints (u₀ ≫ Pi.π (fun _ : I => A.variety) j.val.1)
      (restrictPoints G₀ (fieldPointArrow K L) R₀) :=
    (schemeFibreMap p u₀ v₀ sq (restrictPoints G₀ (fieldPointArrow K L) R₀)).property j
  rw [hp,← markedOrbitNatural]
  apply Additive.toMul.injective
  change fieldPointArrow K ℂ ≫ _ = fieldTowerArrow K L ℂ ≫ fieldPointArrow K L ≫ _
  rw [← Category.assoc,fieldTowerArrow_comp]
#print axioms rankArchActualHz
end Q484.Height
