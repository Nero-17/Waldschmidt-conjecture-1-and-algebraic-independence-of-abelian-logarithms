import Q484.HeightFull.MarkedPhysicalUniform
import Q484.HeightFull.MarkedVectorSection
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
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) (k : Fin E.degree) (R : I → E.points)

open Real WeierstrassCurve.Affine
variable {K : I → Type} [∀ i, Fintype (K i)]

include he hs in
theorem markedPhysicalSection (c : L) (A₀ : Fin 5 → L) (hmodel : VectorAffineModel e A₀)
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
    (Y : I → E.ambientPoints F)
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff) (marksF : ∀ i, K i → A.pointsOver F)
    (vec : I → F) (tor : ∀ i, K i → F)
    (ok : Prop) (good : ok → Good (fun i => E.project _ (Y i)) marksF)
    (hn : ∀ i k, (2:ℕ) • marksF i k ≠ 0)
    (hu : ∀ i k, markedX (aff (marksF i k)) = algebraMap L F (u i k))
    (ht : ∀ i k, markedY (aff (marksF i k)) = algebraMap L F (t i k))
    (base : ∀ i, abscissaLift f model (aff (E.project _
      (restrictPoints E.total (fieldPointArrow L F) (R i)))) = r i)
    (hP : ∀ i k, abscissaLift f model (aff (marksF i k)) = marks i k)
    (hY : ∀ i, N • Y i = j • restrictPoints E.total (fieldPointArrow L F) (R i))
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (hB₀ : ok → ∀ i, ∀ hy : (E.project _ (Y i)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
      vec i = vectorAt E (Y i) (sectionValueAt E e s 2 (E.project _ (Y i)) hy) k / algebraMap L F c)
    (D : ℝ) (hD : 0 ≤ D)
    (units : ok → ∀ i k, jointEnvelope (fun z => tor i k = z ∨ (tor i k)⁻¹ = z) D),
    let a := gridPhysical (markedShort g₂ g₃) j N (fun i => aff (E.project _ (Y i)))
      (fun i l => aff (marksF i l)) vec tor
    jointEnvelope (fun z => ∃ l, ratio (point ok a) l = z)
      (7 * ((1 + B + 4*(A'+T) + Fintype.card (Σ i, K i)*(U₀+D)) * (1+log N))) := by
  intro T
  obtain ⟨b,hb⟩ := vectorSection E e s hs 2
  let V := E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U L 2)
  let b₀ : Γ(E.total.left,V) := b k * algebraMap L Γ(E.total.left,V) c⁻¹
  obtain ⟨A',B,U₀,hA',hB,hU,row⟩ := markedPhysicalUniform E e he V le_rfl b₀ R A₀ hmodel
    g₂ g₃ u t W h hh norm H parallelogram r marks h₀ diff
  refine ⟨A',B,U₀,hA',hB,hU,?_⟩
  intro F _ _ _ f model N j hN hj Y aff inj marksF vec tor ok good hn hu ht base hP hY compat hB₀ D hD units
  refine row F f model N j hN hj (fun i => aff (E.project _ (Y i)))
    (fun i l => aff (marksF i l)) vec tor ok ?_ ?_ hu ht Y
    ((abscissaLift f model).comp (aff.comp (E.project _))) base (fun _ _ => rfl) hP hY
    (fun i => compat _) ?_ D hD units
  · intro ho i
    refine ⟨(map_ne_zero_iff aff inj).mpr (good ho i).1,fun l =>
      ⟨fun eq => ((good ho i).2 l).1 (inj eq),?_⟩⟩
    rw [← map_neg]
    exact fun eq => ((good ho i).2 l).2 (inj eq)
  · intro i l
    rw [← map_nsmul]
    exact (map_ne_zero_iff aff inj).mpr (hn i l)
  · intro ho i hy
    rw [hB₀ ho i hy,hb F (Y i) hy k]
    unfold b₀
    rw [map_mul,AlgHom.commutes,map_inv₀,div_eq_mul_inv]

#print axioms markedPhysicalSection
end Q484.HeightFull
