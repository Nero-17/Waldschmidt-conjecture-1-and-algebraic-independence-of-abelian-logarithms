import Q484.HeightFull.MarkedOrbitVectorWindow
import Q484.HeightFull.MarkedOrbitWindowReceive
import Q484.HeightFull.MarkedOrbitVectorReceive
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
open Q484.Division IsDedekindDomain
open Q484.HeightDisk Q484.Height.MarkedUnit
variable [∀ i, Fintype (K i)]
theorem markedCurveCoefficientUniform {I₀ : Type} [Fintype I₀] {J : I₀ → Type} [∀ i, Fintype (J i)]
    (Cp : Type) [NormedField Cp] [CharZero Cp] (q : ℕ) (g₂ g₃ : L) (u t : ∀ i, J i → L) :
    ∃ C : ℝ, 0 ≤ C ∧ (q:ℝ)^12 ≤ exp C ∧ ∀ (F : Type) [Field F] [Algebra L F] (σ : F →+* Cp) j,
      ‖σ (algebraMap L F (curveCoefficient (fun _ => g₂) (fun _ => g₃) u t j))‖ ≤ exp C := by
  let f : (L →ₐ[ℚ] Cp) × CurveIndex J → ℝ := fun a =>
    ‖a.1 (curveCoefficient (fun _ => g₂) (fun _ => g₃) u t a.2)‖
  obtain ⟨B,hB⟩ := (Set.finite_range f).bddAbove
  let C := max ((q:ℝ)^12) B
  have he : C ≤ exp C := by linarith [Real.add_one_le_exp C]
  refine ⟨C,le_max_of_le_left (by positivity),(le_max_left _ _).trans he,?_⟩
  intro F _ _ σ j
  let τ := (σ.comp (algebraMap L F)).toRatAlgHom
  exact (show f (τ,j) ≤ B from hB ⟨(τ,j),rfl⟩).trans ((le_max_right _ _).trans he)

include he hs in
theorem markedOrbitCurveWindow (c : L) (hc : c ≠ 0) (A₀ : Fin 5 → L)
    (hmodel : VectorAffineModel e A₀) (g₂ g₃ : L) (q : ℕ) [Fact q.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[q] Cp] (u t : ∀ i, Labels K i → L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ H : ℝ, 0 ≤ H ∧
    ∃ B : ℝ, 0 < B ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra L F] (N : ℕ)    (d : ℕ) [NeZero N] (idx : Fin d ≃ Col I (PairIndex I))
    (Z : Type) [AddCommGroup Z] (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (p : Z →+ (I → E.ambientPoints F))
    (hR : ∀ i, p (N • Q) i = restrictPoints E.total (fieldPointArrow L F) (R i))
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff) (mark : ∀ i, K i → A.pointsOver F)
    (vec : ZMod N → Z → (Bool → Fin 2 → A.pointsOver F) → Idx → F)
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (hvec : ∀ x : Multiplicative (Fin d → ZMod N),
      let input := hpOrbitInput Q basis β idx x
      let Y := combined (p input.2.1) (orbitPurePoint (markedVectorBasis E e F β) (x.toAdd ∘ idx.symm))
      let b := fun z i => E.project _ (p z i)
      Good (combined (b input.2.1) input.2.2) (marks mark) →
      ∀ i, ∀ hy : (E.project _ (Y i)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
      vec input.1 input.2.1 input.2.2 i = vectorAt E (Y i) (sectionValueAt E e s 2 (E.project _ (Y i)) hy) k / algebraMap L F c),
    ∀ (place : Ideal (𝓞 L)) [place.IsMaximal] [place.LiesOver (Ideal.span {(q : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp))
    (norm : ∀ v z, ‖σ v z‖ = ‖algebraMap F (receiveField F q place v) z‖)
    (cop : ¬ q ∣ N)
    (tor : ZMod N → Z → (Bool → Fin 2 → A.pointsOver F) → ∀ i, Labels K i → F)
    (D : ℝ)
    (hn : ∀ i j, (2:ℕ) • aff (marks mark i j) ≠ 0)
    (hu : ∀ i j, markedX (aff (marks mark i j)) = algebraMap L F (u i j))
    (ht : ∀ i j, markedY (aff (marks mark i j)) = algebraMap L F (t i j))

        (away : FinitePlace F → Finset (Fin d → ZMod N))
    (aux : ∀ i, K i → Fin 3 → A.pointsOver F)
    (M : WeierstrassCurve F) [M.IsElliptic] [((markedShort g₂ g₃).baseChange F).IsElliptic]
    (h1 : ((markedShort g₂ g₃).baseChange F).a₁ = 0)
    (h2 : ((markedShort g₂ g₃).baseChange F).a₂ = 0)
    (h3 : ((markedShort g₂ g₃).baseChange F).a₃ = 0)
    (h4 : ((markedShort g₂ g₃).baseChange F).a₄ = -M.c₄/48)
    (h6 : ((markedShort g₂ g₃).baseChange F).a₆ = -M.c₆/864)
    (a1 : ∀ v, ‖σ v M.a₁‖ ≤ 1) (a2 : ∀ v, ‖σ v M.a₂‖ ≤ 1)
    (disk : ∀ v, AddSubgroup (M.map (σ v)).toAffine.Point)
    (mem : ∀ v P, P ∈ disk v ↔ P = 0 ∨
      ∃ (x y : Cp) (h : (M.map (σ v)).toAffine.Nonsingular x y), P = .some x y h ∧ (q:ℝ)^12 ≤ ‖x‖),
    let base : Z →+ (I → A.pointsOver F) := {
      toFun := fun z i => E.project _ (p z i)
      map_zero' := by ext i; simp
      map_add' := by intro x y; ext i; simp }
    let atp := fun v => hpWindowBallBad idx Q basis β base (AddMonoidHom.id (A.pointsOver F)) (hpSlopeWindow mark aux)
      ((disk v).comap ((jetPointMap M (σ v)).comp
        ((gridModelEquiv M.toAffine ((markedShort g₂ g₃).baseChange F) h1 h2 h3 h4 h6).symm.toAddMonoidHom.comp aff)))
    let coords := gridPhysicalFamily (markedShort g₂ g₃) base mark aff ZMod.val N vec tor
    (∀ v y, let row := hpOrbitInput Q basis β idx (Multiplicative.ofAdd y)
      let P := fun i => aff (combined (base row.2.1) row.2.2 i)
      Good (K := Labels K) P (fun i j => aff (marks mark i j)) →
      (∀ i, ‖σ v (markedX (P i))‖ ≤ (q:ℝ)^12) →
      (∀ i j, ∀ w ∈ slopeWindow (aff (mark i j)) (aff ∘ aux i j),
        P (.inl i) + w ≠ 0 ∧ ‖σ v (markedX (P (.inl i) + w))‖ ≤ (q:ℝ)^12) →

      ∀ i j, let z := σ v (tor row.1 row.2.1 row.2.2 i j)
        ‖z‖ ≤ exp (66*D)*(q:ℝ)^84 ∧ ‖z⁻¹‖ ≤ exp (66*D)*(q:ℝ)^84) →
    ∀ v y, y ∉ markedSplice place away atp (placeIndex F place v) →
    ∀ l, ‖σ v (ratio (orbitProjectiveGrid Q basis β idx 1
      (Q484.Height.MarkedProjection.projection base mark coords) (Multiplicative.ofAdd y)) l)‖ ≤
        exp (max (4*C) (max B (H+66*D+84*log q))) := by

  obtain ⟨C,hc₀,hC,fixed⟩ := markedCurveCoefficientUniform Cp q g₂ g₃ u t
  obtain ⟨H,hH,B,hB,bound⟩ := markedOrbitVectorWindow (K:=K) E e he s hs k R c hc A₀ hmodel g₂ g₃ q Cp u t
  refine ⟨C,hc₀,H,hH,B,hB,?_⟩
  intro F _ _ _ N d _ idx Z _ Q basis β p hR aff inj mark vec compat hvec place _ _ σ norm cop
    tor D hn hu ht
  exact bound F N d idx Z Q basis β p hR aff inj mark vec compat hvec place σ norm cop
    tor C D hc₀ hC hn hu ht (fun v => fixed F (σ v))
#print axioms markedCurveCoefficientUniform
#print axioms markedOrbitCurveWindow
end Q484.HeightFull

