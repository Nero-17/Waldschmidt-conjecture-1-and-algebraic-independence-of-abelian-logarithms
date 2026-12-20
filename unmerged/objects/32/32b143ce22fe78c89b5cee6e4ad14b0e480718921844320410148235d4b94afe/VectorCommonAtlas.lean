import Q484.HeightFull.VectorCommonSections
import Q484.HeightFull.VectorOpenOverlap
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Filter Topology
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2800000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [CharZero K] {A : AbelianVariety K}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    {V : A.variety.left.Opens} (hV : V ≤ e ⁻¹ᵁ U K (1 : Fin 3))

section
variable (A₀ : AbelianVariety K) (f : A₀.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion f]

private theorem vectorCommonOpenStandard_left (i : Fin 3) :
    ((affine_U K i).preimage f).isoSpec.hom ≫ (standardMap A₀ f i).left =
      (f ⁻¹ᵁ U K i).ι := by
  change _ ≫ ((affine_U K i).preimage f).fromSpec = _
  exact ((affine_U K i).preimage f).isoSpec.hom_inv_id_assoc (f ⁻¹ᵁ U K i).ι

private noncomputable def vectorCommonOpenStandard (i : Fin 3) :
    vectorOpen A₀ (f ⁻¹ᵁ U K i) ≅ standardObject A₀ f i :=
  Over.isoMk ((affine_U K i).preimage f).isoSpec (by
    rw [← Over.w (standardMap A₀ f i),← Category.assoc,vectorCommonOpenStandard_left]
    rfl)

private theorem vectorCommonOpenStandard_map (i : Fin 3) :
    (vectorCommonOpenStandard A₀ f i).hom ≫ standardMap A₀ f i =
      vectorOpenMap A₀ (f ⁻¹ᵁ U K i) :=
  Over.OverMorphism.ext (vectorCommonOpenStandard_left A₀ f i)
end

include hV in
theorem vectorCommonAtlas (deg : E.degree = 1)
    (s : ∀ k, standardObject A e k ⟶ E.total)
    (hs : ∀ k, s k ≫ E.projection = standardMap A e k)
    (j₁ : standardObject A e 1 ⟶ standardObject A e 1)
    (j₂ : standardObject A e 2 ⟶ standardObject A e 2)
    (h₁ : j₁ ≫ standardMap A e 1 = (standardMap A e 1)⁻¹)
    (h₂ : j₂ ≫ standardMap A e 2 = (standardMap A e 2)⁻¹)
    (u : Γ((vectorOpen A V).left, ⊤))
    (atlas : let O := e ⁻¹ᵁ U K (2 : Fin 3)
      let a := vectorOpenLE A (inf_le_left (a := O) (b := V))
      let b := vectorOpenLE A (inf_le_right (a := O) (b := V))
      ∀ (t : schemePoints E.total (vectorOpen A O)) (r : schemePoints E.total (vectorOpen A V)),
      t.toMul ≫ E.projection = vectorOpenMap A O →
      r.toMul ≫ E.projection = vectorOpenMap A V →
      ∃ (D : Fin E.degree → Γ((vectorOpen A (O ⊓ V)).left, ⊤))
        (v : Fin E.degree → Γ((vectorOpen A O).left, ⊤))
        (g : Fin E.degree → Γ((vectorOpen A V).left, ⊤)) (c : Fin E.degree → K),
        restrictPoints E.total a t - restrictPoints E.total b r = E.kernel _ D ∧ c ≠ 0 ∧
        ∀ k, (D k - a.left.appTop (v k) - b.left.appTop (g k)) * b.left.appTop u =
          baseConstant (vectorOpen A (O ⊓ V)) (c k)) :
    ∃ (c : Fin E.degree → K) (t : ∀ k, standardObject A e k ⟶ E.total), c ≠ 0 ∧
      (∀ k, t k ≫ E.projection = standardMap A e k) ∧
      j₁ ≫ t 1 = (t 1)⁻¹ ∧ j₂ ≫ t 2 = (t 2)⁻¹ ∧
      ∀ [Algebra K ℂ] (l : ℂ →+ A.pointsOver ℂ) (p : ℂ → ℂ) (op : ∀ᶠ z in 𝓝[≠] (0 : ℂ), p (-z) = -p z)
    (near : ∀ᶠ z in 𝓝 (0 : ℂ), (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V)
    (punct : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (l z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K (2 : Fin 3))
    (param : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ h, ev (vectorOpenPoint A V (l z) h) u = p z)
    (reg : ∀ y : ℂ → (Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen A V),
      (∀ᶠ z in 𝓝 (0 : ℂ), y z ≫ vectorOpenMap A V = (l z).toMul) →
      ∀ f, AnalyticAt ℂ (fun z => ev (y z) f) 0),
      ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        vectorLocalValue E e t 2 (l z) - vectorLocalValue E e t 1 (l z) =
        vectorPairMap E (algebraMap K ℂ) c (f z + 1 / p z) := by
  let i := (vectorCommonOpenStandard A e 2).hom
  let j := vectorOpenLE A hV ≫ (vectorCommonOpenStandard A e 1).hom
  have hi : (i ≫ s 2) ≫ E.projection = vectorOpenMap A (e ⁻¹ᵁ U K 2) := by
    rw [Category.assoc,hs,vectorCommonOpenStandard_map]
  have hj : (j ≫ s 1) ≫ E.projection = vectorOpenMap A V := by
    unfold j
    rw [Category.assoc,hs,Category.assoc,vectorCommonOpenStandard_map]
    apply Over.OverMorphism.ext
    exact Scheme.homOfLE_ι A.variety.left hV
  obtain ⟨D,v,g,c,hD,hc,h⟩ := atlas (Additive.ofMul (i ≫ s 2)) (Additive.ofMul (j ≫ s 1)) hi hj
  obtain ⟨t,ht,a,b,f⟩ := vectorCommonSections E e deg _ _ i j s hs j₁ j₂ h₁ h₂
    D v g c u hD h hc
  refine ⟨c,t,hc,ht,a,b,?_⟩
  intro inst l p op near punct param reg
  obtain ⟨y,hy,lift⟩ := vectorOpenOverlap e hV l u p near punct param
  exact f l p op y (reg y hy) lift
#print axioms vectorCommonAtlas
end Q484.HeightFull

