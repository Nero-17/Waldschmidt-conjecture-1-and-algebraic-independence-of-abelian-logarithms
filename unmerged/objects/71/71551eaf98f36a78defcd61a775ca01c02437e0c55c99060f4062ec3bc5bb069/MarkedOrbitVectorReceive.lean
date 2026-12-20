import Q484.HeightFull.MarkedVectorReceive
import Q484.HeightFull.MarkedOrbitHeight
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
include he hs in
theorem markedOrbitVectorReceive (c : L) (hc : c ≠ 0) (A₀ : Fin 5 → L)
    (hmodel : VectorAffineModel e A₀) (g₂ g₃ : L) (q : ℕ) [Fact q.Prime] :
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
    let b := fun z i => E.project _ (p z i)
    ¬ q ∣ N →
    ∀ {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
      (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(q : ℤ)})]
      {Cp : Type} [NormedField Cp]
      (embedP : ↥(primesOverFinset place (𝓞 F)) → (F →+* Cp)),
      (∀ v z, ‖embedP v z‖ = ‖algebraMap F (receiveField F q place v) z‖) →
      ∀ v (x : Multiplicative (Fin d → ZMod N)),
      let input := hpOrbitInput Q basis β idx x
      let row := combined (b input.2.1) input.2.2
      Good row (marks mark) →
      (∀ i, ‖embedP v (markedX (aff (row i)))‖ ≤ (q:ℝ)^12) →
      ∀ i, ‖embedP v (vec input.1 input.2.1 input.2.2 i)‖ ≤ B := by
  obtain ⟨B,hB,loc⟩ := markedVectorReceive E e he s hs k (combined R (fun _ _ => 0)) A₀ hmodel q c hc
  refine ⟨B,hB,?_⟩
  intro F _ _ _ N d _ idx Z _ Q basis β p hR aff inj mark vec compat hvec b cop Base _ _ _ place _ _ Cp _ embedP norm v x input row good hx
  let Y := combined (p input.2.1) (orbitPurePoint (markedVectorBasis E e F β) (x.toAdd ∘ idx.symm))
  obtain ⟨hy,hdiv⟩ := markedOrbitLift E e F Q basis β idx p R hR x
  have chart (i : Idx) : ∃ h : (E.project _ (Y i)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
      pivotRatios e 2 (E.project _ (Y i)) h 0 = markedX (aff (row i)) := by
    rw [show E.project _ (Y i) = row i from hy i]
    cases h : aff (row i) with
    | zero => exact False.elim ((good i).1 (inj (h.trans (map_zero aff).symm)))
    | some u t hu =>
      obtain ⟨h',eq⟩ := compat _ _ _ _ h
      exact ⟨h', by rw [eq]; rfl⟩
  choose chart' eq using chart
  let a : Values (F:=F) (fun _ : Idx => Unit) :=
    ⟨0,vec input.1 input.2.1 input.2.2,0,0,0,0⟩
  intro i
  rw [norm]
  refine loc F a Y N input.1.val (NeZero.pos N) input.1.val_lt.le cop hdiv chart'
    (fun j => hvec x good j (chart' j)) place v ?_ i
  intro j
  rw [eq,← norm]
  exact hx j

#print axioms markedOrbitVectorReceive
end Q484.HeightFull
