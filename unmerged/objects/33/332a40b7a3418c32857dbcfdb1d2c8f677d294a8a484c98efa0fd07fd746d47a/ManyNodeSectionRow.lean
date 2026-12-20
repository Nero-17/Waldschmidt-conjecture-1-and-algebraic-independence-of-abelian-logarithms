import Q484.HeightFull.MarkedPhysicalSection
import Q484.HeightFull.MarkedOrbitLift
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
theorem manyNodeSectionRow (c : L) (A₀ : Fin 5 → L) (hmodel : VectorAffineModel e A₀)
    (g₂ g₃ : L) (u t : ∀ i, K i → L)
    {Ω : Type} [Field Ω] (W : WeierstrassCurve.Affine Ω)
    (h : Ω → ℝ) (hh : ∀ x, 0 ≤ h x)
    (norm : ∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
      h (f x) = affineHeight (fun _ : Unit => x))
    (H : W.Point → ℝ)
    (parallelogram : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    (r : I → W.Point) (marks : ∀ i, K i → W.Point) (h₀ : ℝ)
    (diff : ∀ P, |h (markedX P) - 2 * H P| ≤ h₀) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
    (f : F →+* Ω) (model : (((markedShort g₂ g₃).baseChange F).map f).toAffine = W)
    (N j : ℕ) (hN : 0 < N) (hj : j ≤ N)
    (Q : I → A.pointsOver F) (Y : I → E.ambientPoints F) (hy : ∀ i, E.project _ (Y i) = Q i)
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff) (marksF : ∀ i, K i → A.pointsOver F)
    (vec : I → F) (tor : ∀ i, K i → F)
    (ok : Prop) (good : ok → Good Q marksF)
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
    (units : ok → ∀ i k, jointEnvelope (fun z => tor i k = z ∨ (tor i k)⁻¹ = z) D),
    let a := gridPhysical (markedShort g₂ g₃) j N (fun i => aff (Q i))
      (fun i l => aff (marksF i l)) vec tor
    jointEnvelope (fun z => ∃ l, ratio (point ok a) l = z)
      (C * (1+log N)) := by
  obtain ⟨A',B,U₀,hA',hB,hU,row⟩ := markedPhysicalSection E e he s hs k R c A₀ hmodel
    g₂ g₃ u t W h hh norm H parallelogram r marks h₀ diff
  let T := ((Fintype.card I : ℝ) + 2 * Fintype.card (Σ i, K i)) *
        (4 * (∑ i, H (r i)) + 4 * (∑ z : Σ i, K i, H (marks z.1 z.2)) + h₀)
  let C := 7 * (1 + B + 4*(A'+T) + Fintype.card (Σ i, K i)*(U₀+D))
  obtain ⟨nn,_,nz,_⟩ := abscissaComparison W h hh norm H h₀ parallelogram diff
  have hT : 0 ≤ T := by
    have hr := Finset.sum_nonneg (s:=Finset.univ) (f:=fun i => H (r i)) (fun i _ => nn _)
    have hd := Finset.sum_nonneg (s:=Finset.univ) (f:=fun z : Σ i, K i => H (marks z.1 z.2)) (fun i _ => nn _)
    unfold T
    positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro F _ _ _ f model N j hN hj Q Y hy aff inj marksF vec tor ok good hn hu ht base hP hY compat hB₀ units
  have eq : (fun i => E.project _ (Y i)) = Q := funext hy
  subst Q
  unfold C
  rw [mul_assoc]
  exact row F f model N j hN hj Y aff inj marksF vec tor ok good hn hu ht base hP hY compat hB₀ D hD units

open Q484.Height Q484.Crystal
include e in
theorem manyNodePureLift (F : Type) [Field F] [NumberField F] [Algebra L F]
    {N : ℕ} (hN : 0 < N) (Q : I → A.pointsOver F) (hQ : ∀ i, N • Q i = 0) :
    ∃ Y : I → E.ambientPoints F, (∀ i, E.project _ (Y i) = Q i) ∧ (∀ i, N • Y i = 0) := by
  let lift := AddEquiv.ofBijective (torsionProjection N (E.project (Over.mk (fieldSpecMap L F))))
    (markedTorsionBijective E e F N hN)
  exact ⟨fun i => (lift.symm ⟨Q i,hQ i⟩).val,fun i => congrArg Subtype.val (lift.apply_symm_apply ⟨Q i,hQ i⟩),
    fun i => (lift.symm ⟨Q i,hQ i⟩).property⟩
#print axioms manyNodeSectionRow
#print axioms manyNodePureLift
end Q484.HeightFull
