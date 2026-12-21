import Q484.HeightFull.MarkedSectionFamilyDescent
import Q484.HeightFull.MarkedCommonLog
import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.HeightComplex.MarkedSectionChange
import Q484.HeightFull.MarkedUnitGroundDescent
import Q484.HeightFull.TorusChange
import Q484.Geometry.Points
namespace Q484.Height
open CategoryTheory AlgebraicGeometry Q484.Geometry IntegralTorus
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {L F : Type} [Field L] [Field F] [Algebra L F]
    {B : Over (Spec (.of L))} [GrpObj B] [IsCommMonObj B]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of L)))
local notation "U" => Over.mk (fieldSpecMap L F)
local notation "ι" => restrictPoints B (fieldPointArrow L F)

open Q484.HeightFull

theorem markedCommonDescent [Algebra F ℂ] {I : Type} {J : I → Type}
    {T : ∀ i, J i → Over (Spec (.of L))} [∀ i j, GrpObj (T i j)] [∀ i j, IsCommMonObj (T i j)]
    (P : ∀ i, J i → schemePoints B O)
    (s₀ : ∀ i j, schemePoints B O → schemePoints (T i j) O)
    (S : ∀ i j, schemePoints B U → schemePoints (T i j) U)
    (Op : ∀ i, J i → Over (Spec (.of L))) (incl : ∀ i j, Op i j ⟶ B) [∀ i j, Mono (incl i j)]
    (secT : ∀ i j, Op i j ⟶ T i j)
    (chart₀ : ∀ i j b, b ≠ 0 → b ≠ P i j → b ≠ -P i j →
       ∃ u : O ⟶ Op i j, u ≫ incl i j = b.toMul ∧ u ≫ secT i j = (s₀ i j b).toMul)
    (chartT : ∀ i j b, b ≠ 0 → b ≠ ι (P i j) → b ≠ -ι (P i j) →
       ∃ u : U ⟶ Op i j, u ≫ incl i j = b.toMul ∧ u ≫ secT i j = (S i j b).toMul)

    (π₀ : ∀ i j, schemePoints (T i j) O →+ schemePoints B O)
    (κ₀ : ∀ i j, (π₀ i j).ker ≃+ Additive Lˣ)
    (π : ∀ i j, schemePoints (T i j) U →+ schemePoints B U)
    (κ : ∀ i j, (π i j).ker ≃+ Additive Fˣ)
    (inc : ∀ i j, schemeTorus L Unit ⟶ T i j)
    (hi₀ : ∀ i j a, ((κ₀ i j).symm a).val.toMul = unitSections L Unit (fun _ => a) ≫ inc i j)
    (hi : ∀ i j a, ((κ i j).symm a).val.toMul = unitPoint L F Unit (fun _ => a) ≫ inc i j)
    (hs₀ : ∀ i j a, π₀ i j (s₀ i j a) = a) (hs : ∀ i j a, π i j (S i j a) = a)
    {AK AF C E : Type} [AddCommGroup AK] [AddCommGroup AF] [AddCommGroup C] [AddCommGroup E]
    (DK : SigmaExtension AK L) (D : SigmaExtension AF F)
    (φK : schemePoints B O →+ AK) (φ : schemePoints B U →+ AF)
    (surK : Function.Surjective φK) (originPt : AK) (hA : addOrderOf originPt = 0)
    (mapK : AK →+ AF) (mapφ : ∀ a, mapK (φK a) = φ (ι a))
    (embK : AK →+ C) (embF : AF →+ C) (comm : ∀ a, embF (mapK a) = embK a)
    (uniformMap : ℂ →+ C) (uni : ℂ →+ E) (realMap : AF →+ E)
    {σ : ℂ → ℂ} {Λ quasi : ℤ × ℤ →+ ℂ}
    (sigma : SigmaPeriods σ Λ quasi) (kernel : ∀ z, uniformMap z = 0 → ∃ a, Λ a = z)
    (exactness : ∀ z, uni z = 0 ↔ ∃ a, Λ a = z)
    (logK : AK → ℂ) (logF : AF → ℂ) (lawK : ∀ a, uniformMap (logK a) = embK a)
    (lawF : ∀ b, uniformMap (logF b) = embF b) (law : ∀ b, uni (logF b) = realMap b)
    (groundEmb : L →+* ℂ) (hσ : ∀ a, algebraMap F ℂ (algebraMap L F a) = groundEmb a)
    (realizeK : ∀ a b c, groundEmb ((DK.μ a b c).toMul : L) = sigmaMultiply σ (logK a) (logK b) (logK c))
    (realize : ∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) = sigmaMultiply σ (logF a) (logF b) (logF c))
    (hmuF : ∀ i j a b, κ i j ⟨S i j a + S i j b - S i j (a+b), by
      change π i j _ = 0; rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) (φ (ι (P i j)))) :
    ∃ (secK : ∀ i j, schemePoints B O → schemePoints (T i j) O)
      (hsK : ∀ i j a, π₀ i j (secK i j a) = a),
      (∀ i j b, b ≠ 0 → b ≠ P i j → b ≠ -P i j →
        ∃ u : O ⟶ Op i j, u ≫ incl i j = b.toMul ∧ u ≫ secT i j = (secK i j b).toMul) ∧
      (∀ i j b, restrictPoints (T i j) (fieldPointArrow L F) (secK i j b) = S i j (ι b)) ∧
      (∀ i j a b, κ₀ i j ⟨secK i j a + secK i j b - secK i j (a+b), by
        change π₀ i j _ = 0; rw [map_sub,map_add,hsK,hsK,hsK,sub_self]⟩ = DK.μ (φK a) (φK b) (φK (P i j))) := by
  letI := markedGroundInfinite φK surK originPt hA
  refine markedSectionFamilyDescent P s₀ S Op incl secT chart₀ chartT π₀ κ₀ π κ inc hi₀ hi hs₀ hs
    (fun i j a b => DK.μ (φK a) (φK b) (φK (P i j)))
    (fun i j a b => D.μ (φ a) (φ b) (φ (ι (P i j)))) hmuF ?_
  have hlog (a : schemePoints B O) : uni (logK (φK a)) = realMap (φ (ι a)) := by
    rw [← mapφ]
    exact markedCommonLog mapK embK embF uniformMap uni realMap Λ kernel
      (fun r => (exactness _).mpr ⟨r,rfl⟩) logK logF lawK lawF comm law (φK a)
  intro i j a b
  exact markedSectionAnalytic D (φ.comp ι) realMap uni sigma exactness logF law realize groundEmb hσ
    (fun a => logK (φK a)) hlog (P i j) (fun a b => DK.μ (φK a) (φK b) (φK (P i j)))
    (fun a b => realizeK (φK a) (φK b) (φK (P i j))) a b
#print axioms markedCommonDescent
end Q484.Height
