import Q484.MixedFull.TrueVectorScale
open CategoryTheory AlgebraicGeometry NumberField Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.Scales
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Q484.ReceivingFull Q484.Spread MvPolynomial
theorem chosenGoodRowsJoint {K I ρ : Type} [Field K] [NumberField K] [Fintype I] [Fintype ρ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom)
    (i : I) {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (hU : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i) = C.U)
    (R : E.points) (hsil : SilvermanHeight (K := K) A) (dim : ℕ)
    {m deg : ℕ → ℕ} (paper : PaperScale m deg) (k : ℕ) :
    ∀ᶠ stage in atTop, ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
        {n : ℕ} [NeZero (m stage ^ k)] {T : Type} (e : Fin dim ≃ Fin n ⊕ T)
        (label : (Fin n ⊕ T → ZMod (m stage ^ k)) →+ vectorPoints E T F)
        (Q : vectorPoints E T F), (m stage ^ k) • Q.1 = restrictPoints E.total (fieldPointArrow K F) R →
    ∀ {S : Type} {l : ℕ} (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim)) (J : ℕ)
      (q : S → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F),
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (P : Fin n → ρ → MvPolynomial ρ K),
    (∀ a j, aeval C.coord (P a j) = D a (C.coord j)) →
    let W := fun a u => MvPolynomial.map (algebraMap K F) (mixedOtherW e h P a u)
    ∀ (d b : ℕ) (H G : ℝ),
    (∀ u, (q u).totalDegree ≤ d) →
    (∀ t j, (W t j).totalDegree ≤ b) →
    jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) H →
    jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) G →
    ∀ y : FullGrid (Fin n ⊕ T) (m stage ^ k), jointEnvelope (K := F) (fun z => ∃ u, ∃ j : Fin l → ℕ, (∑ i,j i) ≤ J ∧
      letterCoeff (q u) (mixedCoordinates e h C (fun i => D i) ((y.1.val : F) / ((m stage ^ k : ℕ) : F))
        (fun i => (gridBlock Q label y (i.map e)).1)) j = z)
      (trueVectorCost ρ dim l J d b H G (smoothR (m stage)^2)) := by
  filter_upwards [trueVectorHeightScale E f hf i C hU R hsil dim paper k] with stage hx
  intro F _ _ _ n _ T e label Q hQ S l h J q
  let _ := (sectionConstants C).toAlgebra
  intro D P hp W d b H G hd he hc hw
  exact trueVectorJoint e h C label Q J q D P hp d b H G _ hd he hc hw (hx F e label Q hQ)

#print axioms chosenGoodRowsJoint
end Q484.Mixed

