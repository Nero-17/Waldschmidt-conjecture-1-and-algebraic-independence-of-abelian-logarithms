import Q484.HeightFull.VectorOpenSquare
import Q484.AddSection.StandardPoint
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Projection.ProjectiveChart Q484.Local
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)

section
variable (A₀ : AbelianVariety K) (f : A₀.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion f]

private theorem vectorOpenStandard_left (i : Fin 3) :
    ((affine_U K i).preimage f).isoSpec.hom ≫ (standardMap A₀ f i).left =
      (f ⁻¹ᵁ U K i).ι := by
  change _ ≫ ((affine_U K i).preimage f).fromSpec = _
  exact ((affine_U K i).preimage f).isoSpec.hom_inv_id_assoc (f ⁻¹ᵁ U K i).ι

noncomputable def vectorOpenStandard (i : Fin 3) :
    vectorOpen A₀ (f ⁻¹ᵁ U K i) ≅ standardObject A₀ f i :=
  Over.isoMk ((affine_U K i).preimage f).isoSpec (by
    rw [← Over.w (standardMap A₀ f i),← Category.assoc,vectorOpenStandard_left]
    rfl)

theorem vectorOpenStandard_map (i : Fin 3) :
    (vectorOpenStandard A₀ f i).hom ≫ standardMap A₀ f i =
      vectorOpenMap A₀ (f ⁻¹ᵁ U K i) :=
  Over.OverMorphism.ext (vectorOpenStandard_left A₀ f i)
end

theorem vectorOriginLiftAt (i : Fin 3)
    (z : Over.mk (fieldSpecMap K ℂ) ⟶ standardObject A e i)
    (y : A.pointsOver ℂ) (hp : z ≫ standardMap A e i = y.toMul) :
    ∃ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K i,
      restrictPoints E.total z (Additive.ofMul (s i)) = sectionValueAt E e s i y hy := by
  have hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K i := by
    rw [← hp]
    exact ((affine_U K i).preimage e).fromSpec_preimage_self.ge
      (show z.left (⊥ : PrimeSpectrum ℂ) ∈ (⊤ : (standardObject A e i).left.Opens) from trivial)
  have hz : z = chartPull (ambientEval (e ⁻¹ᵁ U K i) y.toMul hy) := by
    apply standardMap_cancel A e i
    rw [hp,chartPoint_eq]
  exact ⟨hy,by rw [hz]; rfl⟩

theorem vectorOriginLift {U₀ V W : Over (Spec (.of K))} (a : W ⟶ U₀) (b : W ⟶ V)
    (p : U₀ ⟶ standardObject A e 2) (q : V ⟶ standardObject A e 1)
    (x : Over.mk (fieldSpecMap K ℂ) ⟶ W) (y : A.pointsOver ℂ)
    (hp : x ≫ a ≫ p ≫ standardMap A e 2 = y.toMul)
    (hq : x ≫ b ≫ q ≫ standardMap A e 1 = y.toMul) :
    ∃ (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
      (hr : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1),
      restrictPoints E.total (x ≫ a) (Additive.ofMul (p ≫ s 2)) = sectionValueAt E e s 2 y hy ∧
      restrictPoints E.total (x ≫ b) (Additive.ofMul (q ≫ s 1)) = sectionValueAt E e s 1 y hr := by
  obtain ⟨hy,ht⟩ := vectorOriginLiftAt E e s 2 ((x ≫ a) ≫ p) y (by simpa only [Category.assoc] using hp)
  obtain ⟨hr,hu⟩ := vectorOriginLiftAt E e s 1 ((x ≫ b) ≫ q) y (by simpa only [Category.assoc] using hq)
  exact ⟨hy,hr,(congrArg Additive.ofMul (Category.assoc (x ≫ a) p (s 2)).symm).trans ht,
    (congrArg Additive.ofMul (Category.assoc (x ≫ b) q (s 1)).symm).trans hu⟩

#print axioms vectorOriginLift
end Q484.HeightFull

