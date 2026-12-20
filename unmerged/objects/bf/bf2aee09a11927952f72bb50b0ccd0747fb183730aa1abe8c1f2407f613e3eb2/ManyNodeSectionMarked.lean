import Q484.JointCrystal.ManyNodeSectionRow
import Q484.JointCrystal.ManyNodeMarkedRow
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

open Q484.JointCrystal
local notation "Lab" => Labels K
local notation "Idx" => I ⊕ (Bool × Fin 2)
variable [∀ i, Fintype (Labels K i)]
include he hs in
theorem manyNodeSectionMarked (c : L) (A₀ : Fin 5 → L) (hmodel : VectorAffineModel e A₀)
    (g₂ g₃ : L) (u t : ∀ i, Lab i → L)
    {Ω : Type} [Field Ω] (W : WeierstrassCurve.Affine Ω)
    (h : Ω → ℝ) (hh : ∀ x, 0 ≤ h x)
    (norm : ∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
      h (f x) = affineHeight (fun _ : Unit => x))
    (H : W.Point → ℝ)
    (parallelogram : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    (r : I → W.Point) (marks₀ : ∀ i, Lab i → W.Point) (h₀ : ℝ)
    (diff : ∀ P, |h (markedX P) - 2 * H P| ≤ h₀) (D : ℝ) (hD : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
    (f : F →+* Ω) (model : (((markedShort g₂ g₃).baseChange F).map f).toAffine = W)
    (N j : ℕ) (hN : 0 < N) (hj : j ≤ N)
    (Q : I → A.pointsOver F) (Y : I → E.ambientPoints F) (hy : ∀ i, E.project _ (Y i) = Q i)
    (b : Fin 2 → A.pointsOver F) (hb : ∀ i, N • b i = 0)
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff) (marksF : ∀ i, K i → A.pointsOver F)
    (vec : Idx → F) (tor : ∀ i, Lab i → F)
    (ok : Prop) (good : ok → Good Q marksF ∧ ∀ i, b i ≠ 0)
    (hn : ∀ i k, (2:ℕ) • marksF i k ≠ 0)
    (hu : ∀ i l, markedX (aff (marksF i l)) = algebraMap L F (u (.inl i) l))
    (ht : ∀ i l, markedY (aff (marksF i l)) = algebraMap L F (t (.inl i) l))
    (base : ∀ i, abscissaLift f model (aff (E.project _
      (restrictPoints E.total (fieldPointArrow L F) (R i)))) = r i)
    (hP : ∀ i l, abscissaLift f model (aff (marksF i l)) = marks₀ (.inl i) l)
    (hY : ∀ i, N • Y i = j • restrictPoints E.total (fieldPointArrow L F) (R i))
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (hB₀ : ok → ∀ i, ∀ hy : (E.project _ (Y i)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
      vec (.inl i) = vectorAt E (Y i) (sectionValueAt E e s 2 (E.project _ (Y i)) hy) k / algebraMap L F c)
    (hB : ok → ∀ i, ∀ Z : E.ambientPoints F, E.project _ Z = b i → N • Z = 0 →
      ∀ hy : (E.project _ Z).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
      vec (.inr (true,i)) = vectorAt E Z (sectionValueAt E e s 2 (E.project _ Z) hy) k / algebraMap L F c)
    (units : ok → ∀ i l, jointEnvelope (fun z => tor (.inl i) l = z ∨ (tor (.inl i) l)⁻¹ = z) D),
    let a := gridPhysical (J:=Lab) (markedShort g₂ g₃) j N (fun i => aff (combined Q (fun _ => b) i))
      (fun i l => aff (marks marksF i l)) (manyNodeMarkedVector vec) tor
    jointEnvelope (fun z => ∃ l, ratio (point ok a) l = z) (C * (1+log N)) := by
  obtain ⟨C,hC,row⟩ := manyNodeSectionRow (K:=Lab) E e he s hs k (combined R (fun _ _ => 0))
    c A₀ hmodel g₂ g₃ u t W h hh norm H parallelogram (combined r (fun _ _ => 0)) marks₀ h₀ diff D hD
  refine ⟨C,hC,?_⟩
  intro F _ _ _ f model N j hN hj Q Y hy b hb aff inj marksF vec tor ok good hn hu ht base hP hY compat hB₀ hB units
  obtain ⟨Z,hz,hzn⟩ := manyNodePureLift E e F hN b hb
  refine row F f model N j hN hj (combined Q (fun _ => b)) (combined Y (fun _ => Z)) ?_ aff inj
    (marks marksF) (manyNodeMarkedVector vec) tor ok ?_ ?_ ?_ ?_ ?_ ?_ ?_ compat ?_ ?_
  · rintro (i|⟨_,i⟩)
    · exact hy i
    · exact hz i
  · intro ho
    exact (combined_good _ _ _).mpr ⟨(good ho).1,fun _ => (good ho).2⟩
  · rintro (i|i) l
    · exact hn i l
    · exact Empty.elim l
  · rintro (i|i) l
    · exact hu i l
    · exact Empty.elim l
  · rintro (i|i) l
    · exact ht i l
    · exact Empty.elim l
  · rintro (i|i)
    · exact base i
    · change abscissaLift f model (aff (E.project _ (restrictPoints E.total (fieldPointArrow L F) 0))) = 0
      rw [map_zero,map_zero,map_zero,map_zero]
  · rintro (i|i) l
    · exact hP i l
    · exact Empty.elim l
  · rintro (i|⟨_,i⟩)
    · exact hY i
    · change N • Z i = j • restrictPoints E.total (fieldPointArrow L F) 0
      rw [hzn,map_zero,smul_zero]
  · rintro ho (i|⟨_ | _,i⟩)
    · exact hB₀ ho i
    · exact hB ho i _ (hz i) (hzn i)
    · exact hB ho i _ (hz i) (hzn i)
  · rintro ho (i|i) l
    · exact units ho i l
    · exact Empty.elim l
#print axioms manyNodeSectionMarked
end Q484.HeightFull
