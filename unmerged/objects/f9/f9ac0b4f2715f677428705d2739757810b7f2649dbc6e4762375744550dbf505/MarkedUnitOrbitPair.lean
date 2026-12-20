import Q484.HeightFull.MarkedUnitKernelBaseChange
import Q484.HeightFull.MarkedUnitChartBaseChange
import Q484.HeightFull.MarkedUnitSectionBaseChange
namespace Q484.Height.MarkedProjectionData
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height.IntegralTorus
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3000000
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {B T : Over (Spec (CommRingCat.of K))} [GrpObj B] [IsCommMonObj B]
    [GrpObj T] [IsCommMonObj T]

open Q484.Height.MarkedUnit Q484.HeightFull
theorem hpMarkedOrbitPair
    (p₀ : schemePoints T (Over.mk (𝟙 (Spec (.of K)))) →+
      schemePoints B (Over.mk (𝟙 (Spec (.of K)))))
    (κ₀ : p₀.ker ≃+ Additive Kˣ)
    (p : schemePoints T (Over.mk (fieldSpecMap K F)) →+ schemePoints B (Over.mk (fieldSpecMap K F)))
    (κ : p.ker ≃+ Additive Fˣ) (inc : schemeTorus K Unit ⟶ T)
    (hi₀ : ∀ a, (κ₀.symm a).val.toMul = unitSections K Unit (fun _ => a) ≫ inc)
    (hi : ∀ a, (κ.symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ inc)
    {U : Over (Spec (.of K))} (incl : U ⟶ B) [Mono incl] (s : U ⟶ T)
    (S₀ : schemePoints B (Over.mk (𝟙 (Spec (.of K)))) → schemePoints T (Over.mk (𝟙 (Spec (.of K)))))
    (S : schemePoints B (Over.mk (fieldSpecMap K F)) → schemePoints T (Over.mk (fieldSpecMap K F)))
    (hs₀ : ∀ b, p₀ (S₀ b) = b) (hs : ∀ b, p (S b) = b)
    (x : schemePoints T (Over.mk (𝟙 (Spec (.of K)))))
    (hp : restrictPoints B (fieldPointArrow K F) (p₀ x) =
      p (restrictPoints T (fieldPointArrow K F) x))
    (h : ∃ u : Over.mk (𝟙 (Spec (.of K))) ⟶ U,
      u ≫ incl = (p₀ x).toMul ∧ u ≫ s = (S₀ (p₀ x)).toMul)
    (h' : ∃ v : Over.mk (fieldSpecMap K F) ⟶ U,
      v ≫ incl = (restrictPoints B (fieldPointArrow K F) (p₀ x)).toMul ∧
      v ≫ s = (S (restrictPoints B (fieldPointArrow K F) (p₀ x))).toMul) :

    (∀ u : Kˣ, restrictPoints T (fieldPointArrow K F) (κ₀.symm (Additive.ofMul u)).val =
        (κ.symm (Additive.ofMul (Units.map (algebraMap K F).toMonoidHom u))).val) ∧
    restrictPoints T (fieldPointArrow K F) (S₀ (p₀ x)) =
      S (restrictPoints B (fieldPointArrow K F) (p₀ x)) ∧
    markedCoordinate p κ S hs (restrictPoints T (fieldPointArrow K F) x) =
      Units.map (algebraMap K F).toMonoidHom (markedCoordinate p₀ κ₀ S₀ hs₀ x) := by
  have diff : ∀ u : Kˣ, restrictPoints T (fieldPointArrow K F) (κ₀.symm (Additive.ofMul u)).val =
        (κ.symm (Additive.ofMul (Units.map (algebraMap K F).toMonoidHom u))).val := by
    intro a
    apply Additive.toMul.injective
    change fieldPointArrow K F ≫ (κ₀.symm (Additive.ofMul a)).val.toMul = _
    rw [hi₀,← Category.assoc,hpUnitBaseChange,hi]
    rfl
  have same := markedChartBaseChange incl s S₀ S (p₀ x) h h' 
  exact ⟨diff,same,markedCoordinate_baseChange p₀ κ₀ S₀ hs₀ p κ S hs (algebraMap K F)
    (restrictPoints B (fieldPointArrow K F)) (restrictPoints T (fieldPointArrow K F))
    diff x hp same⟩

#print axioms hpMarkedOrbitPair
end Q484.Height.MarkedProjectionData
