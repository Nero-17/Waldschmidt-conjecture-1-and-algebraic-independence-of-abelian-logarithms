import Q484.HeightFull.MarkedParameterUniform
import Q484.HeightFull.AbscissaLift
import Q484.HeightFull.MarkedPhysicalGeometry
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {L I : Type} [Field L] [NumberField L] [Fintype I] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U L 2) ≤ V)
    (b₀ : Γ(E.total.left,V)) (R : I → E.points)



open Real WeierstrassCurve.Affine
variable {K : I → Type} [∀ i, Fintype (K i)]

include he hV in
theorem markedPhysicalUniform (A₀ : Fin 5 → L) (hmodel : VectorAffineModel e A₀)
    (g₂ g₃ : L) (u t : ∀ i, K i → L)
    {Ω : Type} [Field Ω] (W : WeierstrassCurve.Affine Ω)
    (h : Ω → ℝ) (hh : ∀ x, 0 ≤ h x)
    (norm : ∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
      h (f x) = affineHeight (fun _ : Unit => x))
    (H : W.Point → ℝ)
    (parallelogram : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    (r : I → W.Point) (marks : ∀ i, K i → W.Point) (h₀ : ℝ)
    (diff : ∀ P, |h (markedX P) - 2 * H P| ≤ h₀) :
    let T := ((Fintype.card I : ℝ) + 2 * Fintype.card (Σ i, K i)) *
        (4 * (∑ i, H (r i)) + 4 * (∑ z : Σ i, K i, H (marks z.1 z.2)) + h₀)
    ∃ A' B U₀ : ℝ, 0 ≤ A' ∧ 0 ≤ B ∧ 0 ≤ U₀ ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
    (f : F →+* Ω) (model : (((markedShort g₂ g₃).baseChange F).map f).toAffine = W)
    (N j : ℕ) (hN : 0 < N) (hj : j ≤ N)
    (Q : I → Point ((markedShort g₂ g₃).baseChange F))
    (P : ∀ i, K i → Point ((markedShort g₂ g₃).baseChange F))
    (vec : I → F) (tor : ∀ i, K i → F)
    (ok : Prop) (good : ok → Good Q P)
    (hn : ∀ i k, (2:ℕ) • P i k ≠ 0)
    (hu : ∀ i k, markedX (P i k) = algebraMap L F (u i k))
    (ht : ∀ i k, markedY (P i k) = algebraMap L F (t i k))
    (Y : I → E.ambientPoints F) (projectPoint : E.ambientPoints F →+ W.Point)
    (base : ∀ i, projectPoint (restrictPoints E.total (fieldPointArrow L F) (R i)) = r i)
    (hQ : ok → ∀ i, abscissaLift f model (Q i) = projectPoint (Y i))
    (hP : ∀ i k, abscissaLift f model (P i k) = marks i k)
    (hY : ∀ i, N • Y i = j • restrictPoints E.total (fieldPointArrow L F) (R i))
    (compat : ∀ i x y h, Q i = .some x y h →
      ∃ hy : (E.project _ (Y i)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
        pivotRatios e 2 (E.project _ (Y i)) hy = ![x,y,1])
    (hB₀ : ok → ∀ i, ∀ hy : (Y i).toMul.left (⊥ : PrimeSpectrum F) ∈ V,
      vec i = ambientEval V (Y i).toMul hy b₀)
    (D : ℝ) (hD : 0 ≤ D)
    (units : ok → ∀ i k, jointEnvelope (fun z => tor i k = z ∨ (tor i k)⁻¹ = z) D),
    let a := gridPhysical (markedShort g₂ g₃) j N Q P vec tor
    jointEnvelope (fun z => ∃ l, ratio (point ok a) l = z)
      (7 * ((1 + B + 4*(A'+T) + Fintype.card (Σ i, K i)*(U₀+D)) * (1+log N))) := by
  intro T
  obtain ⟨A',B,hA',hB,row⟩ := markedPhysicalRow E e he V hV b₀ R A₀ hmodel
    g₂ g₃ u t W h hh norm H parallelogram r marks h₀ diff
  obtain ⟨U₀,hU,params⟩ := markedParameterUniform u t
  refine ⟨A',B,U₀,hA',hB,hU,?_⟩
  intro F _ _ _ f model N j hN hj Q P vec tor ok good hn hu ht Y projectPoint base hQ hP hY compat hB₀ D hD units a
  obtain ⟨c,b,hc,hb,cost,fin,arch⟩ := markedPhysicalUnits a ok (U₀+D) (add_nonneg hU hD)
    (fun ho i k => markedPhysicalMultiply _ _ (params F _ i k (P i k) (hu i k) (ht i k))
      (units ho i k))
  have full := row F f model N j hN hj Q P vec tor ok good hn hu ht Y projectPoint base
    hQ hP hY compat hB₀ c b (Fintype.card (Σ i, K i)*(U₀+D)) 0
    (by positivity) le_rfl hc hb cost
    (fun ho v i k => ⟨_,le_rfl,by simpa only [zero_mul,add_zero] using fin ho v i k⟩)
    (fun ho v i k => ⟨_,le_rfl,by simpa only [zero_mul,add_zero] using arch ho v i k⟩)
  simpa only [zero_mul,add_zero] using full

#print axioms markedPhysicalUniform
end Q484.HeightFull
