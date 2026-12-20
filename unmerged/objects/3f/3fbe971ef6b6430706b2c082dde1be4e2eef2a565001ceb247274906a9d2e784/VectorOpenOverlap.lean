import Q484.HeightFull.VectorOpenPoint
import Q484.HeightFull.VectorOriginLift
import Q484.AddSection.Eval
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Filter Topology
open Q484.Projection.ProjectiveChart Q484.AddGraph Q484.Local
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K}
    (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]


theorem vectorOpenOverlap {V : A.variety.left.Opens} (hV : V ≤ e ⁻¹ᵁ U K (1 : Fin 3))
    (l : ℂ →+ A.pointsOver ℂ) (u : Γ((vectorOpen A V).left, ⊤)) (p : ℂ → ℂ)
    (near : ∀ᶠ z in 𝓝 (0 : ℂ), (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V)
    (punct : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ (e ⁻¹ᵁ U K (2 : Fin 3)))
    (param : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ h, ev (vectorOpenPoint A V (l z) h) u = p z) :
    let a := vectorOpenLE A (inf_le_left (a := (e ⁻¹ᵁ U K (2 : Fin 3))) (b := V))
    let b := vectorOpenLE A (inf_le_right (a := (e ⁻¹ᵁ U K (2 : Fin 3))) (b := V))
    let i := (vectorOpenStandard A e 2).hom
    let j := vectorOpenLE A hV ≫ (vectorOpenStandard A e 1).hom
    ∃ y : ℂ → (Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen A V),
      (∀ᶠ z in 𝓝 (0 : ℂ), y z ≫ vectorOpenMap A V = (l z).toMul) ∧
      ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ x : Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen A ((e ⁻¹ᵁ U K (2 : Fin 3)) ⊓ V),
        x ≫ b = y z ∧ ev (y z) u = p z ∧
        x ≫ a ≫ i ≫ standardMap A e 2 = (l z).toMul ∧
        x ≫ b ≫ j ≫ standardMap A e 1 = (l z).toMul := by
  intro a b i j
  let y := fun z => if h : (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V then
    vectorOpenPoint A V (l z) h else vectorOpenPoint A V (l 0) near.self_of_nhds
  refine ⟨y,?_,?_⟩
  · filter_upwards [near] with z hz
    rw [show y z = vectorOpenPoint A V (l z) hz from dif_pos hz,vectorOpenPoint_fac]
  filter_upwards [near.filter_mono nhdsWithin_le_nhds,punct,param] with z hv hz hp
  have hy : y z = vectorOpenPoint A V (l z) hv := dif_pos hv
  obtain ⟨ha,hb⟩ := vectorOpenPoint_inf A (e ⁻¹ᵁ U K (2 : Fin 3)) V (l z) hz hv
  refine ⟨vectorOpenPoint A ((e ⁻¹ᵁ U K (2 : Fin 3)) ⊓ V) (l z) ⟨hz,hv⟩,hb.trans hy.symm,by rw [hy]; exact hp hv,?_,?_⟩
  · unfold a i
    rw [vectorOpenStandard_map,← Category.assoc,ha,vectorOpenPoint_fac]
  · unfold b j
    rw [Category.assoc,vectorOpenStandard_map,← Category.assoc,hb,
      ← Category.assoc,vectorOpenPoint_le,vectorOpenPoint_fac]

#print axioms vectorOpenOverlap
end Q484.HeightFull
