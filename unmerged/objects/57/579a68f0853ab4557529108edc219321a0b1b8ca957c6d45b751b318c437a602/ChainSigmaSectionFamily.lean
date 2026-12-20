import Q484.SingleCrystal.ChainSigmaSectionOrdinary
import Q484.HeightFull.MarkedSectionFamilyDescent
namespace Q484.JointCrystal
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height Q484.Height.IntegralTorus Q484.HeightFull
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {L F : Type} [Field L] [Field F] [Algebra L F]
    {B : Over (Spec (.of L))} [GrpObj B] [IsCommMonObj B]
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of L)))
local notation "U" => Over.mk (fieldSpecMap L F)
local notation "ι" => restrictPoints B (fieldPointArrow L F)

theorem chainSigmaSectionFamily [Infinite (schemePoints B O)] {I : Type} {J : I → Type}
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
    (μ₀ : ∀ i, J i → schemePoints B O → schemePoints B O → Additive Lˣ)
    (muF : ∀ i, J i → schemePoints B U → schemePoints B U → Additive Fˣ)
    (hmuF : ∀ i j a b, κ i j ⟨S i j a + S i j b - S i j (a+b), by
      change π i j _ = 0; rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = muF i j a b)
    (compat : ∀ i j a b, Additive.ofMul (Units.map (algebraMap L F).toMonoidHom
      (μ₀ i j a b).toMul) = muF i j (ι a) (ι b)) :
    (∀ i j (g : F ≃ₐ[L] F) a, a ≠ 0 → a ≠ ι (P i j) → a ≠ -ι (P i j) →
      g • S i j a = S i j (g • a)) ∧
    (∀ i j a, a = 0 ∨ a = ι (P i j) ∨ a = -ι (P i j) →
      ∃ x, S i j a = restrictPoints (T i j) (fieldPointArrow L F) x) := by
  obtain ⟨t,_,_,same,_⟩ := markedSectionFamilyDescent P s₀ S Op incl secT chart₀ chartT
    π₀ κ₀ π κ inc hi₀ hi hs₀ hs μ₀ muF hmuF compat
  exact ⟨fun i j => chainSigmaSectionOrdinary (incl i j) (secT i j) (P i j) (S i j) (chartT i j),
    fun i j => chainSigmaSectionSpecial (P i j) (S i j) (t i j) (same i j)⟩
#print axioms chainSigmaSectionFamily
end Q484.JointCrystal
