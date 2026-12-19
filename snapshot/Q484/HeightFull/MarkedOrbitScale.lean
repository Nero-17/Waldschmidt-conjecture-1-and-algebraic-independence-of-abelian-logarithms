import Q484.HeightFull.MarkedOrbitHeight
import Q484.HeightFull.MarkedHeightScale
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) (k : Fin E.degree) (R : I → E.points)

open Real WeierstrassCurve.Affine
open Q484.Crystal Q484.Height
open Q484.Height.MarkedProjection
variable {K : I → Type} [∀ i, Fintype (Labels K i)]
local notation "Idx" => (I ⊕ (Bool × Fin 2))
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
open Q484.Scales Filter
include he hs in
theorem markedOrbitScale (c : L) (A₀ : Fin 5 → L) (hmodel : VectorAffineModel e A₀)
    (g₂ g₃ : L) (u t : ∀ i, Labels K i → L)
    {Ω : Type} [Field Ω] (W : WeierstrassCurve.Affine Ω)
    (h : Ω → ℝ) (hh : ∀ x, 0 ≤ h x)
    (norm : ∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
      h (f x) = affineHeight (fun _ : Unit => x))
    (H : W.Point → ℝ)
    (parallelogram : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    (r : I → W.Point) (D₀ : ∀ i, Labels K i → W.Point) (h₀ : ℝ)
    (diff : ∀ P, |h (markedX P) - 2 * H P| ≤ h₀) :
    ∀ D : ℝ, 0 ≤ D → ∀ {m deg : ℕ → ℕ}, PaperScale m deg → ∀ a : ℕ,
    ∀ᶠ n in atTop, ∀ w : ℕ, 2 ≤ w →
    let N := m n ^ a
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
    (f : F →+* Ω) (model : (((markedShort g₂ g₃).baseChange F).map f).toAffine = W)
    (d : ℕ) [NeZero N] (idx : Fin d ≃ Col I (PairIndex I))
    (Z : Type) [AddCommGroup Z] (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (p : Z →+ (I → E.ambientPoints F))
    (hR : ∀ i, p (N • Q) i = restrictPoints E.total (fieldPointArrow L F) (R i))
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff) (mark : ∀ i, K i → A.pointsOver F)
    (vec : ZMod N → Z → (Bool → Fin 2 → A.pointsOver F) → Idx → F)
    (tor : ZMod N → Z → (Bool → Fin 2 → A.pointsOver F) → ∀ i, Labels K i → F)
    (hn : ∀ i j, (2:ℕ) • mark i j ≠ 0)
    (hu : ∀ i j, markedX (aff (marks mark i j)) = algebraMap L F (u i j))
    (ht : ∀ i j, markedY (aff (marks mark i j)) = algebraMap L F (t i j))
    (base : ∀ i, abscissaLift f model (aff (E.project _
      (restrictPoints E.total (fieldPointArrow L F) (R i)))) = r i)
    (hP : ∀ i j, abscissaLift f model (aff (marks mark i j)) = D₀ i j)
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (hvec : ∀ x : Multiplicative (Fin d → ZMod N),
      let input := hpOrbitInput Q basis β idx x
      let Y := combined (p input.2.1) (orbitPurePoint (markedVectorBasis E e F β) (x.toAdd ∘ idx.symm))
      let b := fun z i => E.project _ (p z i)
      Good (combined (b input.2.1) input.2.2) (marks mark) →
      ∀ i, ∀ hy : (E.project _ (Y i)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
      vec input.1 input.2.1 input.2.2 i = vectorAt E (Y i) (sectionValueAt E e s 2 (E.project _ (Y i)) hy) k / algebraMap L F c)
    (htor : ∀ x : Multiplicative (Fin d → ZMod N),
      let input := hpOrbitInput Q basis β idx x
      let b := fun z i => E.project _ (p z i)
      Good (combined (b input.2.1) input.2.2) (marks mark) →
      ∀ i j, let v := tor input.1 input.2.1 input.2.2 i j
      jointEnvelope (fun z => v = z ∨ v⁻¹ = z) D),
    let b := fun z i => E.project _ (p z i)
    let coords := gridPhysicalFamily (markedShort g₂ g₃) b mark aff ZMod.val N vec tor
    let pts := orbitProjectiveGrid Q basis β idx 1 (Q484.Height.MarkedProjection.projection b mark coords)
    ∃ baseH : ℝ, 0 ≤ baseH ∧ baseH ≤ smoothR (m n)^w ∧
      ∀ y : Fin d → ZMod N, jointEnvelope (fun z => ∃ l, ratio (pts (Multiplicative.ofAdd y)) l = z) baseH := by
  intro D hD m deg hscale a
  obtain ⟨C,hC,orbit⟩ := markedOrbitHeight E e he s hs k R c A₀ hmodel g₂ g₃ u t
    W h hh norm H parallelogram r D₀ h₀ diff D hD
  filter_upwards [markedHeightScale hscale a hC] with n bound
  intro w hw N F _ _ _ f model d _ idx Z _ Q basis β p hR aff inj mark vec tor hn hu ht base hP compat
    hvec htor b coords pts
  refine ⟨_,bound.1,bound.2 w hw,?_⟩
  intro y
  exact orbit F f model N d idx Z Q basis β p hR aff inj mark vec tor hn hu ht base hP compat
    (Multiplicative.ofAdd y) (hvec _) (htor _)

#print axioms markedOrbitScale
end Q484.HeightFull
