import Q484.AddSection.BaseVector
import Q484.Projection.TorsorSection
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

variable {K I : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)

private theorem vectorOnSpec {R : Type} [CommRing R] [Algebra K R]
    (a b : Over.mk (chartBase K R) ⟶ E.total)
    (h : a ≫ E.projection = b ≫ E.projection) :
    ∃ B : Fin E.degree → R, ∀ (L : Type) [Field L] [Algebra K L] (φ : R →ₐ[K] L),
      vectorAt E (Additive.ofMul (chartPull φ ≫ a)) (Additive.ofMul (chartPull φ ≫ b)) =
        fun d => φ (B d) := by
  refine ⟨fun d => (Scheme.ΓSpecIso (.of R)).hom (E.torsorDifference a b h d), ?_⟩
  intro L _ _ φ
  apply vectorAt_unique
  refine Eq.trans ?_ (E.torsorDifference_spec (chartPull φ ≫ a)
    (chartPull φ ≫ b) (by rw [Category.assoc, Category.assoc, h]))
  rw [E.torsorDifference_natural a b h (chartPull φ)]
  apply congrArg (E.kernel (Over.mk (fieldSpecMap K L)))
  funext d
  let v := E.torsorDifference a b h d
  let f := Spec.map (CommRingCat.ofHom φ.toRingHom)
  change (Scheme.ΓSpecIso (.of L)).inv (φ ((Scheme.ΓSpecIso (.of R)).hom v)) = f.appTop v
  have hv : (Scheme.ΓSpecIso (.of L)).hom (f.appTop v) = φ ((Scheme.ΓSpecIso (.of R)).hom v) :=
    ConcreteCategory.congr_hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ.toRingHom)) v
  rw [← hv]
  exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of L)).hom_inv_id _

theorem vectorSection (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) (i : I) :
    ∃ B : Fin E.degree → Γ(E.total.left,E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i)),
      ∀ (L : Type) [Field L] [Algebra K L] (b : E.ambientPoints L)
        (hy : (E.project _ b).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K i)
        (d : Fin E.degree),
        vectorAt E b (sectionValueAt E e s i (E.project _ b) hy) d =
          ambientEval (E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i)) b.toMul hy (B d) := by
  have := Q484.Projection.affineProjection E
  let V := E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i)
  have hU := (affine_U K i).preimage e
  have hV : IsAffineOpen V := hU.preimage E.projection.left
  let T := Over.mk (chartBase K Γ(E.total.left,V))
  let a : T ⟶ E.total := Over.homMk hV.fromSpec (sectionAlgebra_fromSpec V hV)
  let f := Spec.map (E.projection.left.appLE (e ⁻¹ᵁ U K i) V le_rfl)
  have hf : f ≫ (standardMap A e i).left = a.left ≫ E.projection.left :=
    IsAffineOpen.SpecMap_appLE_fromSpec E.projection.left hU hV le_rfl
  let q : T ⟶ standardObject A e i := Over.homMk f (by
    rw [← Over.w (standardMap A e i), ← Category.assoc, hf, Category.assoc,
      Over.w E.projection, Over.w a])
  have hq : q ≫ standardMap A e i = a ≫ E.projection := Over.OverMorphism.ext hf
  obtain ⟨B,hB⟩ := vectorOnSpec E a (q ≫ s i) (by rw [Category.assoc,hs,hq])
  refine ⟨B,?_⟩
  intro L _ _ b hy d
  let φ := ambientEval V b.toMul hy
  have ha : chartPull φ ≫ a = b.toMul :=
    Over.OverMorphism.ext (ambientEval_fromSpec V b.toMul hy hV)
  have he : chartPull φ ≫ q = chartPull (ambientEval _ (E.project _ b).toMul hy) := by
    apply standardMap_cancel A e i
    rw [chartPoint_eq,Category.assoc,hq,← Category.assoc,ha]
    rfl
  have hb := hB L φ
  rw [ha,← Category.assoc,he] at hb
  exact congrFun hb d

#print axioms vectorSection

/-- In a parametrization equivariant for the vector kernel, the coordinate
relative to the graph of a lift is the difference of the fibre parameters. -/
theorem vectorSectionGraph (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) (i : I) :
    ∃ B : Fin E.degree → Γ(E.total.left,E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i)),
      ∀ (L : Type) [Field L] [Algebra K L]
        (u : (Fin E.degree → L) → E.ambientPoints L)
        (hu : ∀ t, u t = E.ambientKernel L t + u 0)
        (t ζ : Fin E.degree → L)
        (hy : (E.project _ (u t)).toMul.left (⊥ : PrimeSpectrum L) ∈ e ⁻¹ᵁ U K i),
        sectionValueAt E e s i (E.project _ (u t)) hy = u ζ →
        ∀ d : Fin E.degree, t d - ζ d =
          ambientEval (E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U K i)) (u t).toMul hy (B d) := by
  obtain ⟨B,hB⟩ := vectorSection E e s hs i
  refine ⟨B,?_⟩
  intro L _ _ u hu t ζ hy hz d
  have hv : vectorAt E (u t) (u ζ) = t - ζ := by
    apply vectorAt_unique
    rw [map_sub,hu t,hu ζ,add_sub_add_right_eq_sub]
  have hb := hB L (u t) hy d
  rw [hz,hv] at hb
  exact hb

#print axioms vectorSectionGraph
end Q484.HeightFull
