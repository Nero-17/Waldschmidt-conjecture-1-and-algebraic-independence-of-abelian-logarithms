import Q484.HeightFull.MarkedChartLiftEq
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
open Q484.Height Q484.Crystal Q484.Height.MarkedProjectionData
variable {F : Type} [Field F] [Algebra L F] [CharZero F]
  {G : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G]
  (liftV : I → (G ⟶ E.total)) [∀ i, IsMonHom (liftV i)]
  {N d : ℕ} [NeZero N] {K : I → Type}
local notation "Idx" => (I ⊕ (Bool × Fin 2))
theorem markedChartVector (k : Fin E.degree) (c : L)
    (mark : ∀ i, K i → A.pointsOver F) (idx : Fin d ≃ Col I (PairIndex I)) :
    let Z := schemePoints G (Over.mk (fieldSpecMap L F))
    let p := AddMonoidHom.pi (fun i => mapFieldPoints (L:=F) (liftV i))
    ∀ (Q : Z) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β : killedBy N (A.pointsOver F) ≃+ ZMod N × ZMod N)
    (vec : ZMod N → Z → (Bool → Fin 2 → A.pointsOver F) → Idx → F)
    (hvec : ∀ r z Y, Good (fun i => E.project _ (p z i)) mark → (∀ a j, Y a j ≠ 0) →
      ∀ i, let x := chartVectorLifts E liftV (𝟙 A.variety) e s N z Y i
      ∃ hy : (E.project _ x).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
        vec r z Y i = vectorAt E x (sectionValueAt E e s 2 (E.project _ x) hy) k / algebraMap L F c),
    ∀ x : Multiplicative (Fin d → ZMod N),
      let input := hpOrbitInput Q basis β idx x
      let Y := combined (p input.2.1) (orbitPurePoint (markedVectorBasis E e F β) (x.toAdd ∘ idx.symm))
      let b := fun z i => E.project _ (p z i)
      Good (combined (b input.2.1) input.2.2) (marks mark) →
      ∀ i, ∀ hy : (E.project _ (Y i)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
      vec input.1 input.2.1 input.2.2 i = vectorAt E (Y i) (sectionValueAt E e s 2 (E.project _ (Y i)) hy) k / algebraMap L F c := by
  intro Z p Q basis β vec hvec
  intro x input Y b' good i hi'
  obtain ⟨h₁,h₂⟩ := (combined_good _ _ _).mp good
  have hv := hvec input.1 input.2.1 input.2.2 h₁ h₂ i
  have hlift : chartVectorLifts E liftV (𝟙 A.variety) e s N input.2.1 input.2.2 = Y :=
    markedChartLift_eq E e s liftV β input.2.1 (x.toAdd ∘ idx.symm)
  rw [hlift] at hv
  exact hv.choose_spec


#print axioms markedChartVector
end Q484.HeightFull
