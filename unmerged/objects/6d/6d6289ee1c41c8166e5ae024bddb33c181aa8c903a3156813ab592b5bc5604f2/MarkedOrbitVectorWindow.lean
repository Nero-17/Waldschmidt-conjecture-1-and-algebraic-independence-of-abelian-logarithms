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
include he hs in
theorem markedOrbitVectorWindow (c : L) (hc : c ≠ 0) (A₀ : Fin 5 → L)
    (hmodel : VectorAffineModel e A₀) (g₂ g₃ : L) (q : ℕ) [Fact q.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[q] Cp] (u t : ∀ i, Labels K i → L) :
    ∃ H : ℝ, 0 ≤ H ∧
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
    (C D : ℝ) (hc₀ : 0 ≤ C) (hC : (q:ℝ)^12 ≤ exp C)
    (hn : ∀ i j, (2:ℕ) • aff (marks mark i j) ≠ 0)
    (hu : ∀ i j, markedX (aff (marks mark i j)) = algebraMap L F (u i j))
    (ht : ∀ i j, markedY (aff (marks mark i j)) = algebraMap L F (t i j))
    (fixed : ∀ v j, ‖σ v (algebraMap L F (curveCoefficient (fun _ => g₂) (fun _ => g₃) u t j))‖ ≤ exp C)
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
  obtain ⟨H,hH,par⟩ := markedParameterReceive Cp u t
  obtain ⟨B,hB,vecBound⟩ := markedOrbitVectorReceive (K:=K) E e he s hs k R c hc A₀ hmodel g₂ g₃ q
  refine ⟨H,hH,B,hB,?_⟩
  intro F _ _ _ N d _ idx Z _ Q basis β p hR aff inj mark vec compat hvec place _ _ σ norm cop
    tor C D hc₀ hC hn hu ht fixed away aux M _ _ h1 h2 h3 h4 h6 a1 a2 disk mem base atp coords units
  apply markedOrbitWindowReceive place q σ cop idx Q basis β g₂ g₃ base mark aff vec tor
    C B D H hc₀ hC u t hn hu ht fixed
    (fun v i j => par F (σ v) _ i j _ (hu i j) (ht i j)) away aux M h1 h2 h3 h4 h6 a1 a2 disk mem
  intro v y row P good hx window
  refine ⟨?_,units v y good hx window⟩
  have hg : Good (combined (base row.2.1) row.2.2) (marks mark) := by
    intro i
    refine ⟨fun eq => (good i).1 (by unfold P; rw [eq,map_zero]),fun j => ⟨?_,?_⟩⟩
    · exact fun eq => ((good i).2 j).1 (congrArg aff eq)
    · intro eq
      apply ((good i).2 j).2
      unfold P
      rw [eq,map_neg]
  intro i
  exact (vecBound F N d idx Z Q basis β p hR aff inj mark vec compat hvec cop place σ norm
    v (Multiplicative.ofAdd y) hg hx i).trans (by linarith [Real.add_one_le_exp B])
#print axioms markedOrbitVectorWindow
end Q484.HeightFull


