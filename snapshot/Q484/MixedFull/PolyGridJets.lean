import Q484.QuantFull.RegularGridClose
import Q484.Local.PlaceIndex
import Q484.Division.Receive

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj Classical NumberField
namespace Q484.Mixed
open Q484.ReceivingFull Q484.Main Q484.Division Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase
open Q484.Local Q484.Smooth Q484.General
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false

theorem polyGridJets {K F L T : Type} [Field K] [NumberField K] [Algebra K ℂ]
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
    (bad : FinitePlace F → Finset (FullGrid (Fin n ⊕ T) N)) :
    let embed := fun w : ↥(receivingPlaces F place) =>
      algebraMap F (receiveField F p place ((receivingIndex F place).symm w))
    let Y := fun (y : FullGrid (Fin n ⊕ T) N) (i : Option (Fin dim)) => (gridBlock 0 label y (i.map e)).1
    (∀ w y, y ∉ bad w.val → ∀ (keep : mixedKeep C (Y y)) j t,
      ‖embed w (sectionValue C.U (C.coord t) (Y y j).toMul.left (keep j))‖ ≤ H) →
    ∀ w y, y ∉ bad w.val → ∀ (keep : mixedKeep C (Y y)) j t (k : Fin n → ℕ),
      ‖embed w (sectionJet C D (Y y j) (keep j) (C.coord t) k)‖ * δ ^ (∑ i, k i) ≤ max 1 H := by
  intro embed Y hb w y hy keep j t k
  let v := (receivingIndex F place).symm w
  have hcoord (i) : ‖σ v (sectionValue C.U (C.coord i) (Y y j).toMul.left (keep j))‖ ≤ H := by
    rw [hs]
    exact hb w y hy keep j i
  obtain ⟨_,hseries⟩ := ctrl D hD τ (Y y j) (keep j) (σ v) hcoord
  have ht := (hseries t).1 k
  rw [hs] at ht
  exact ht.trans (le_max_right _ _)

end Q484.Mixed
