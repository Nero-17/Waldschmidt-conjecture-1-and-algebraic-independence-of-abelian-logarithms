import Q484.HeightFull.MarkedPhysicalSection
import Q484.HeightFull.MarkedOrbitLift
import Q484.HeightComplex.MarkedPhysicalGalois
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
include he hs in
theorem markedOrbitHeight (c : L) (A₀ : Fin 5 → L) (hmodel : VectorAffineModel e A₀)
    (g₂ g₃ : L) (u t : ∀ i, Labels K i → L)
    {Ω : Type} [Field Ω] (W : WeierstrassCurve.Affine Ω)
    (h : Ω → ℝ) (hh : ∀ x, 0 ≤ h x)
    (norm : ∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
      h (f x) = affineHeight (fun _ : Unit => x))
    (H : W.Point → ℝ)
    (parallelogram : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    (r : I → W.Point) (D₀ : ∀ i, Labels K i → W.Point) (h₀ : ℝ)
    (diff : ∀ P, |h (markedX P) - 2 * H P| ≤ h₀) :
    ∀ D : ℝ, 0 ≤ D → ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
    (f : F →+* Ω) (model : (((markedShort g₂ g₃).baseChange F).map f).toAffine = W)
    (N d : ℕ) [NeZero N] (idx : Fin d ≃ Col I (PairIndex I))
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
    (x : Multiplicative (Fin d → ZMod N)),
    let input := hpOrbitInput Q basis β idx x
    let Y := combined (p input.2.1) (orbitPurePoint (markedVectorBasis E e F β) (x.toAdd ∘ idx.symm))
    let b := fun z i => E.project _ (p z i)
    let ok := Good (combined (b input.2.1) input.2.2) (marks mark)
    let coords := gridPhysicalFamily (markedShort g₂ g₃) b mark aff ZMod.val N vec tor
    (ok → ∀ i, ∀ hy : (E.project _ (Y i)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
      vec input.1 input.2.1 input.2.2 i = vectorAt E (Y i) (sectionValueAt E e s 2 (E.project _ (Y i)) hy) k / algebraMap L F c) →
    (ok → ∀ i j, let v := tor input.1 input.2.1 input.2.2 i j
      jointEnvelope (fun z => v = z ∨ v⁻¹ = z) D) →
    jointEnvelope (fun z => ∃ l, ratio (orbitProjectiveGrid Q basis β idx 1
      (Q484.Height.MarkedProjection.projection b mark coords) x) l = z) (C * (1+log N)) := by
  intro D hD
  let R' := combined R (fun _ _ => 0)
  let r' := combined r (fun _ _ => 0)
  obtain ⟨A',B,U₀,hA',hB,hU,row⟩ := markedPhysicalSection E e he s hs k R' c A₀ hmodel
    g₂ g₃ u t W h hh norm H parallelogram r' D₀ h₀ diff
  let T := ((Fintype.card Idx : ℝ) + 2 * Fintype.card (Σ i, Labels K i)) *
        (4 * (∑ i, H (r' i)) + 4 * (∑ z : Σ i, Labels K i, H (D₀ z.1 z.2)) + h₀)
  let C := 7 * (1 + B + 4*(A'+T) + Fintype.card (Σ i, Labels K i)*(U₀+D))
  obtain ⟨nn,_,nz,_⟩ := abscissaComparison W h hh norm H h₀ parallelogram diff
  have hT : 0 ≤ T := by
    have hr := Finset.sum_nonneg (s:=Finset.univ) (f:=fun i => H (r' i)) (fun i _ => nn _)
    have hd := Finset.sum_nonneg (s:=Finset.univ) (f:=fun z : Σ i, Labels K i => H (D₀ z.1 z.2)) (fun i _ => nn _)
    unfold T
    positivity
  refine ⟨C,by unfold C; positivity,?_⟩
  intro F _ _ _ f model N d _ idx Z _ Q basis β p hR aff inj mark vec tor hn hu ht base hP compat x
    input Y b ok coords hv units
  obtain ⟨hy,hdiv⟩ := markedOrbitLift E e F Q basis β idx p R hR x
  have eq : (fun i => E.project _ (Y i)) = combined (b input.2.1) input.2.2 := funext hy
  have hg : ok → Good (fun i => E.project _ (Y i)) (marks mark) := by rw [eq]; exact id
  have htors (i : Idx) (j : Labels K i) : (2:ℕ) • marks mark i j ≠ 0 := by
    cases i with
    | inl i => exact hn i j
    | inr _ => exact Empty.elim j
  have hbase (i : Idx) : abscissaLift f model (aff (E.project _
      (restrictPoints E.total (fieldPointArrow L F) (R' i)))) = r' i := by
    cases i with
    | inl i => exact base i
    | inr i =>
      change abscissaLift f model (aff (E.project _ (restrictPoints E.total (fieldPointArrow L F) 0))) = 0
      rw [map_zero,map_zero,map_zero,map_zero]
  have result := row F f model N input.1.val (NeZero.pos N) input.1.val_lt.le Y aff inj
    (marks mark) (vec input.1 input.2.1 input.2.2) (tor input.1 input.2.1 input.2.2)
    ok hg htors hu ht hbase hP hdiv compat hv D hD units
  have pa : orbitProjectiveGrid Q basis β idx 1 (Q484.Height.MarkedProjection.projection b mark coords) x =
      point ok (gridPhysical (markedShort g₂ g₃) input.1.val N (fun i => aff (E.project _ (Y i)))
        (fun i l => aff (marks mark i l)) (vec input.1 input.2.1 input.2.2)
        (tor input.1 input.2.1 input.2.2)) := by
    dsimp only [orbitProjectiveGrid]
    rw [one_zsmul]
    have pr : (fun i => aff (E.project _ (Y i))) =
        (fun i => aff (combined (b input.2.1) input.2.2 i)) := funext fun i => congrArg aff (hy i)
    rw [pr]
    rfl
  rw [pa]
  unfold C
  rw [mul_assoc]
  exact result

#print axioms markedOrbitHeight
end Q484.HeightFull
