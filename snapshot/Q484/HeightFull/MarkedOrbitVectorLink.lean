import Q484.HeightFull.MarkedOrbitCommonChart
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false
open Q484.Height Q484.HeightGrid Q484.Main Q484.Curve WeierstrassCurve.Affine
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]
    [Algebra L ℂ] [Algebra F ℂ] [IsScalarTower L F ℂ] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (c g₂ g₃ : L) (data : MarkedArchClassical E e s c g₂)
    [(((markedShort g₂ g₃).baseChange L).baseChange ℂ).IsElliptic]
    (u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange L).baseChange ℂ).Point)
    (rep : ∀ y : A.pointsOver ℂ,
      ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange L).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange L).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
include rep in
theorem markedOrbitVectorLink
    (degE : E.degree = 1) (k : Fin E.degree)
    (hproj : ∀ a b, E.project _ (data.expV (a,b)) = data.projC a)
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1]) :
    let moveL := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
    let proj := moveL.toAddMonoidHom.comp (u.toAddMonoidHom.comp data.projC)
    let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    let ψ := move.trans (moveL.symm.trans u.symm)
    let idF := mapFieldPoints (L:=F) (𝟙 A.variety)
    Function.Injective idF ∧
    (∀ x : A.pointsOver F, x ≠ 0 → (idF x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2) ∧
    (∀ x, ψ (complexPointEmbedding (markedShort g₂ g₃) F (aff x)) =
      restrictPoints A.variety (changeArrow (IsScalarTower.toAlgHom L F ℂ)) (idF x)) ∧
    (∀ a b, uni a ≠ 0 → data.expV (a,b + data.ζ a) =
      vectorLocalAtZero E e s (ψ (uni a)) + vectorPairMap E (algebraMap L ℂ) (fun _ => c) b) ∧
    (∀ a b, E.project _ (data.expV (a,b)) = ψ (uni a)) := by
  intro moveL proj move uni ψ idF
  have hid (x : A.pointsOver F) : idF x = x := by
    apply Additive.toMul.injective
    exact Category.comp_id x.toMul
  obtain ⟨hp,hch⟩ := markedArchUniChart (F:=F) E e s degE (fun _ => c) k g₂ g₃ data u
  refine ⟨fun x y h => (hid x).symm.trans (h.trans (hid y)),?_,?_,hch,fun a b => (hproj a b).trans (hp a).symm⟩
  · intro x hx
    rw [hid]
    cases h : aff x with
    | zero => exact (hx (inj (h.trans (map_zero aff).symm))).elim
    | some y z h₀ => exact (compat x y z h₀ h).choose
  · intro x
    rw [hid]
    exact markedArchPsi e g₂ g₃ u rep aff inj compat x
#print axioms markedOrbitVectorLink
end Q484.HeightFull
