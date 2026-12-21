import ChartJoin
import Q484.Curve.ArcTranscendental
import Q484.Curve.SectionTwelveFourHighJoinN7
namespace Q484.Curve
open Q484.HeightFull
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry Q484.Local Module CategoryTheory Q484.Geometry Q484.Rank
open scoped TensorProduct CategoryTheory.MonObj Matrix
attribute [local instance] fieldPointModule endTensorModule endRatAlgebra
variable {F : Type} [Field F] [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] {I : Type*} [Fintype I] {g : ℕ}
set_option maxHeartbeats 7000000 in
abbrev chartActualStatement (F K : Type) [Field F] [Field K] [Algebra F K]
    (g : ℕ) (I : Type*) [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [Fintype I] : Prop :=
    ∀ (Bfac : I → AbelianVariety ℚ),
    let A := fun i => modelBaseObject (Bfac i) F
    let iso := fun i => modelBaseIso (Bfac i) F
    let d := fun i => finrank F (lieSpace (A i).variety (A i).origin)
    ∀
    (pull : Module.Dual F (Fin g → F) →ₗ[F] Module.Dual K (Derivation F K K))
    (n c m : I → ℕ) [∀ i, NeZero (n i)] (σ τ : I → Type*) [∀ i, Fintype (σ i)] [∀ i, Fintype (τ i)]
    (J : (Fin g → F) ≃ₗ[F] (∀ i, Fin (c i) → Fin (d i) → F))
    (Cfac : ∀ i, (A i).parameters (Fin (d i))) (hgfac : ∀ i, (A i).goodParameters (Cfac i))
    (D : I → Type*) [∀ i, DivisionRing (D i)] [∀ i, Algebra ℚ (D i)]
    (R : ∀ i, (ℚ ⊗[ℤ] fieldEndRing (Bfac i) F) ≃ₐ[ℚ] D i)
    (W : ∀ i, (F ⊗[ℚ] D i) ≃ₐ[F] (σ i → Matrix (Fin (n i)) (Fin (n i)) F))
    (W' : ∀ i, (F ⊗[ℚ] D i) ≃ₐ[F] (τ i → Matrix (Fin (n i)) (Fin (n i)) F))
    , ∃ (a : (Σ i, σ i) → ℕ)
    (T : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : σ i, Fin (n i) × Fin (a ⟨i,s⟩)) → F)),
    (∀ (j : Σ i, σ i) (b : Fin (a j))
        (g : (Bfac j.1).variety ⟶ (Bfac j.1).variety) [IsMonHom g],
      (Matrix.of fun v k => T j.1 (Pi.single k 1) ⟨j.2,v,b⟩) *
        (A j.1).trivialExtension.coordinateMatrix (Cfac j.1)
          ((A j.1).trivial_goodParameters (Cfac j.1) (hgfac j.1))
          ((Cfac j.1).pull (fieldEndLift (A j.1) (Bfac j.1) (iso j.1) g)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift (A j.1) (Bfac j.1) (iso j.1) g))) =
      W j.1 ((1 : F) ⊗ₜ[ℚ] R j.1 (rationalTensor (fieldEndRing (Bfac j.1) F)
        (fieldEnd (Bfac j.1) F g))) j.2 * (Matrix.of fun v k => T j.1 (Pi.single k 1) ⟨j.2,v,b⟩)) ∧     ∃ (b : (Σ i, τ i) → ℕ)
    (U : ∀ i, (Fin (d i) → F) ≃ₗ[F] ((Σ s : τ i, Fin (n i) × Fin (b ⟨i,s⟩)) → F)),
    (∀ (j : Σ i, τ i) (r : Fin (b j))
        (g : (Bfac j.1).variety ⟶ (Bfac j.1).variety) [IsMonHom g],
      (Matrix.of fun v k => U j.1 (Pi.single k 1) ⟨j.2,v,r⟩) *
        (A j.1).trivialExtension.coordinateMatrix (Cfac j.1)
          ((A j.1).trivial_goodParameters (Cfac j.1) (hgfac j.1))
          ((Cfac j.1).pull (fieldEndLift (A j.1) (Bfac j.1) (iso j.1) g)
            (MonObj.one_comp (X := fieldSource F) (fieldEndLift (A j.1) (Bfac j.1) (iso j.1) g))) =
      W' j.1 ((1 : F) ⊗ₜ[ℚ] R j.1 (rationalTensor (fieldEndRing (Bfac j.1) F)
        (fieldEnd (Bfac j.1) F g))) j.2 * (Matrix.of fun v k => U j.1 (Pi.single k 1) ⟨j.2,v,r⟩)) ∧
    (∑ j, finrank K (Submodule.span K (Set.range (fun r p => pull
      ((LinearMap.proj p).comp (stackedProjection n d c σ a T J j r))))) *
      (a j - m j.1 * n j.1)) =
    ∑ j, finrank K (Submodule.span K (Set.range (fun r p => pull
      ((LinearMap.proj p).comp (stackedProjection n d c τ b U J j r))))) *
      (b j - m j.1 * n j.1)

universe us ut ud
set_option maxHeartbeats 7000000 in
theorem sectionTwelveChartActual {S L : Type} [CommRing S] [IsDomain S] [Algebra F S]
    [NontriviallyNormedField L] [Algebra F L] (x : S →ₐ[F] L)
    (hk : Algebra.trdeg F (FractionRing S) ≤ 1)
    (hx : ¬ ∃ y : S →ₐ[F] F, ∀ a, x a = algebraMap F L (y a)) (w : S) (hw : w ≠ 0) :
    let O := PrimeSpectrum.basicOpen w
    letI : Algebra F Γ(Spec (.of S), O) := sectionAlgebra (A := Over.mk (chartBase F S)) O
    letI := basicOpenDomain w hw
    let K := FractionRing Γ(Spec (.of S), O)
    chartActualStatement.{_,us,ut,ud} F K g I := by
  obtain ⟨t,ht⟩ := arc_transcendental x hx
  let O := PrimeSpectrum.basicOpen w
  letI : Algebra F Γ(Spec (.of S), O) := sectionAlgebra (A := Over.mk (chartBase F S)) O
  letI := basicOpenDomain w hw
  change chartActualStatement.{_,us,ut,ud} F (FractionRing Γ(Spec (.of S), O)) g I
  intro Bfac A iso d pull n c m hn σ τ hσ hτ J Cfac hgfac D hd ad R W Wp
  exact sectionTwelveBothSplitChartJoin (F:=F) (k:=ℚ) (I:=I) (V:=Fin g → F) x hk t ht w hw
    pull n d c m σ τ J A Bfac iso Cfac hgfac D R W Wp
#print axioms sectionTwelveChartActual
end Q484.Curve
