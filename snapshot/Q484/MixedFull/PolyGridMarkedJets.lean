import Q484.MixedFull.PolyGridJets
import Q484.MixedFull.TrueTowerMarkedBlock
import Q484.MixedFull.TrueVectorFinite
import Q484.Local.PlaceIndex
import Q484.Division.Receive

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Classical NumberField
namespace Q484.Mixed
open Q484.ReceivingFull Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth Q484.General
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem polyGridMarkedJets {K F L T : Type} [Fintype T] [DecidableEq T] [Field K] [NumberField K] [Algebra K ℂ]
    [Field F] [NumberField F] [Algebra K F]
    [NontriviallyNormedField L] [CompleteSpace L] [IsUltrametricDist L] [CharZero L] [Algebra K L]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {n dim N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    {params : E.parameters (Fin n)} {good : chartGood params}
    {ep : (Fin n → L) → E.ambientPoints L}
    {C : RegularChart E.total base ρ} {H δ : ℝ}
    {D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U)}
    (ctrl : jetControl E params good ep C H δ)
    (hD : SectionDirectionsL (E := E) C params good D)
    (τ : F →ₐ[K] ℂ) (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → F →ₐ[K] L)
    (hs : ∀ v a, ‖σ v a‖ = ‖algebraMap F (receiveField F p place v) a‖)
    (e : Fin dim ≃ Fin n ⊕ T)
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
    (hl : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
    (ac : Bool → ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop)
    (other : Bool → FinitePlace F → FullGrid (Fin n) N → Prop) :
    let bad := fun v => markedBad (T := T) (fun s => jointGood place (ac s) (other s) v)
    let embed := fun w : ↥(receivingPlaces F place) =>
      algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
    let Y := fun (y : FullGrid (Fin n ⊕ T) N) (i : Option (Fin dim)) => (gridBlock 0 label y (i.map e)).1
    (∀ w s y, ac s w y → ∀ (keep : chartKeep C 0 pureLabel y) j t,
      ‖embed w (sectionValue C.U (C.coord t) (gridBlock 0 pureLabel y j).toMul.left (keep j))‖ ≤ H) →
    ∀ w y, y ∉ bad w.val → ∀ (keep : mixedKeep C (Y y)) j t (k : Fin n → ℕ),
      ‖embed w (sectionJet C D (Y y j) (keep j) (C.coord t) k)‖ * δ ^ (∑ i, k i) ≤ max 1 H := by
  intro bad embed Y hb
  refine polyGridJets ctrl hD τ p place σ hs e label bad ?_
  intro w y hy keep i t
  have hy' : y ∉ markedBad (fun s => ac s w) := by
    rw [← trueTowerMarkedJoint place ac other w]
    exact hy
  let R := fun z : E.ambientPoints F => ∀ hz : z.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U,
    ‖embed w (sectionValue C.U (C.coord t) z.toMul.left hz)‖ ≤ H
  refine trueVectorProject e C 0 label pureLabel hl y R ?_ keep i (keep i)
  intro r hkeep j _
  have hr : ac r.isSome w (mixedHeightProj r y) := by
    by_contra hnot
    exact hy' (Finset.mem_filter.mpr ⟨Finset.mem_univ _,r,hnot⟩)
  simp only [Prod.fst_zero,ite_self] at hkeep ⊢
  exact hb w _ _ hr hkeep j t

#print axioms polyGridMarkedJets
end Q484.Mixed
