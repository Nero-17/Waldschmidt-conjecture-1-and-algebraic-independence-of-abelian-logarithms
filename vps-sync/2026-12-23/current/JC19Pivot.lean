import JAB12N9A2
open CategoryTheory AlgebraicGeometry Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local
open scoped CategoryTheory.MonObj Classical Fin.CommRing
namespace Q484.Main
open Q484.Projection.ProjectiveChart Q484.Projection
open Q484.PositiveSection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

def originPivotNonzeroC19 {K F I : Type} [Field K] [NormedField F]
    (z : Spec (.of F) ⟶ space I K) (k : I) (hk : inChart z k) (i : I) : Prop :=
  affineCoord z k hk i ≠ (0 : F)

theorem originPivotCriterionC19 {K F I : Type} [Field K] [NormedField F]
    (z : Spec (.of F) ⟶ space I K) (k : I) (hk : inChart z k) (i : I)
    (hne : originPivotNonzeroC19 z k hk i) : inChart z i :=
  (affineCoord_ne z k hk i).mp hne

theorem projectedPivotCardC19 {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} (E : VectorExtension A) {n N : ℕ} [NeZero N]
    (label : (Fin n → ZMod N) →+ fieldRows E.total F) (hi : Function.Injective label)
    {I : Type} (f : A.variety.left ⟶ space I K) (i : I)
    (hp : ((projectAmbient E F (label 0)).toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∈ U K i)
    (D : ℕ)
    (intersection : ∀ j : I, (∃ P : A.pointsOver F,
        (P.toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∈ U K j) →
      ∃ T : Finset (A.pointsOver F), T.card ≤ D ∧
        ∀ P : A.pointsOver F, N • P = 0 →
          (P.toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∉ U K j → P ∈ T) :
    (univ.filter fun u : Fin n → ZMod N =>
      ((projectAmbient E F (label u)).toMul.left ≫ f) (⊥ : PrimeSpectrum F) ∉ U K i).card ≤ D := by
  exact projectedBadCardAB E label hi f i hp D intersection
end Q484.Main
