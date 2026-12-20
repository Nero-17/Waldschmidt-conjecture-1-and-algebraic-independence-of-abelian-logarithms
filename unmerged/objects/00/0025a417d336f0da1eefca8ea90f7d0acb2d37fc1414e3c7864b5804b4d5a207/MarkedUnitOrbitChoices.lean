import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.HeightFull.MarkedUnitKernelChoice
import Q484.HeightFull.MarkedUnitChartChoice
namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Height.IntegralTorus
open Q484.Height Q484.Height.MarkedProjectionData
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {K I : Type} [Field K]
    {B T : Over (Spec (CommRingCat.of K))} [GrpObj B] [IsCommMonObj B]
    [GrpObj T] [IsCommMonObj T]
    (π : T ⟶ B) [IsMonHom π] (inc : schemeTorus K Unit ⟶ T)
    {t : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K)))}
    (sq : IsPullback inc t π 1)
    {U : I → Over (Spec (CommRingCat.of K))}
    (incl : ∀ i, U i ⟶ B) [∀ i, IsOpenImmersion (incl i).left] [∀ i, Mono (incl i)]
    (s : ∀ i, U i ⟶ T) (idx : B.left → I)
    (cover : ∀ x, x ∈ Set.range (incl (idx x)).left)
set_option quotPrecheck false
local notation "src" => Over.mk (𝟙 (Spec (.of K)))
include cover sq in
theorem markedOrbitChoices (hs : ∀ i, s i ≫ π = incl i)
    (mul₀ : ∀ a b : Additive Kˣ, unitSections K Unit (fun _ => a+b) ≫ inc =
      (unitSections K Unit (fun _ => a) ≫ inc) * (unitSections K Unit (fun _ => b) ≫ inc)) :
    ∃ (κ₀ : (markedGroundMap π).ker ≃+ Additive Kˣ)
      (S₀ : schemePoints B src → schemePoints T src),
    (∀ a, (κ₀.symm a).val.toMul = unitSections K Unit (fun _ => a) ≫ inc) ∧
    (∀ b, markedGroundMap π (S₀ b) = b) ∧
    ∀ (F : Type) [Field F] [Algebra K F],
      (∀ a b : Additive Fˣ, unitPoint K F Unit (fun _ => a+b) ≫ inc =
        (unitPoint K F Unit (fun _ => a) ≫ inc) * (unitPoint K F Unit (fun _ => b) ≫ inc)) →
      ∃ (κ : (mapFieldPoints (L := F) π).ker ≃+ Additive Fˣ)
        (S : schemePoints B (Over.mk (fieldSpecMap K F)) → schemePoints T (Over.mk (fieldSpecMap K F))),
        (∀ a, (κ.symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ inc) ∧
        (∀ b, mapFieldPoints π (S b) = b) ∧
        (∀ b, restrictPoints T (fieldPointArrow K F) (S₀ b) =
          S (restrictPoints B (fieldPointArrow K F) b)) ∧
        ∀ b : schemePoints B (Over.mk (fieldSpecMap K F)), let i := idx (b.toMul.left (⊥ : PrimeSpectrum F))
             ∃ u : Over.mk (fieldSpecMap K F) ⟶ U i, u ≫ incl i = b.toMul ∧ u ≫ s i = (S b).toMul := by
  obtain ⟨k,hk⟩ := hpKernelChoice π inc sq (markedGroundMap π) (fun _ => rfl)
    (unitSections K Unit) (unitSections K Unit).bijective mul₀
  obtain ⟨S₀,h₀⟩ := markedChartChoice incl s idx cover (𝟙 (Spec (.of K)))
  refine ⟨k,S₀,hk,?_,?_⟩
  · intro b
    obtain ⟨u,hu,ht⟩ := h₀ b
    apply Additive.toMul.injective
    change (S₀ b).toMul ≫ π = _
    rw [← ht,Category.assoc,hs,hu]
  intro F _ _ mul
  obtain ⟨l,hl⟩ := hpKernelChoice π inc sq (mapFieldPoints (L := F) π) (fun _ => rfl)
    (unitPoint K F Unit) unitPoint_bijective mul
  obtain ⟨S,h⟩ := markedChartChoice incl s idx cover (fieldSpecMap K F)
  refine ⟨l,S,hl,?_,?_,h⟩
  · intro b
    obtain ⟨u,hu,ht⟩ := h b
    apply Additive.toMul.injective
    change (S b).toMul ≫ π = _
    rw [← ht,Category.assoc,hs,hu]
  intro b
  let i := idx (b.toMul.left (⊥ : PrimeSpectrum K))
  apply markedChartBaseChange (incl i) (s i) S₀ S b (h₀ b)
  have hf := h (restrictPoints B (fieldPointArrow K F) b)
  have e : (restrictPoints B (fieldPointArrow K F) b).toMul.left (⊥ : PrimeSpectrum F) =
      b.toMul.left (⊥ : PrimeSpectrum K) := by
    change b.toMul.left ((fieldSpecMap K F) (⊥ : PrimeSpectrum F)) = _
    rw [Subsingleton.elim (α := PrimeSpectrum K) ((fieldSpecMap K F) (⊥ : PrimeSpectrum F)) ⊥]
  rw [e] at hf
  exact hf

#print axioms markedOrbitChoices
end Q484.HeightFull


