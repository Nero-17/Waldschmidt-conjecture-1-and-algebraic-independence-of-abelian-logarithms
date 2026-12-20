import Q484.Curve.SectionTwelveSecondSplitN7
namespace Q484.Curve
open AlgebraicGeometry Q484.Local Module CategoryTheory Q484.Geometry Q484.Rank
open scoped TensorProduct CategoryTheory.MonObj Matrix
attribute [local instance] fieldPointModule endTensorModule endRatAlgebra
variable {F k : Type} [Field k] [Field F] [Algebra k F] {V I : Type*} [AddCommGroup V] [Module F V]
    [IsAlgClosed F] [CharZero F]  [Fintype I]

abbrev chartBothStatement (F k : Type) [Field k] [Field F] [Algebra k F]
    (K : Type) [Field K] [Algebra F K] (V I : Type*) [AddCommGroup V] [Module F V]
    [IsAlgClosed F] [CharZero F] [Fintype I] : Prop :=
    ∀
    (pull : Module.Dual F V →ₗ[F] Module.Dual K (Derivation F K K))
    (n d c m : I → ℕ) [∀ i, NeZero (n i)] (σ τ : I → Type*) [∀ i, Fintype (σ i)] [∀ i, Fintype (τ i)]
    (J : V ≃ₗ[F] (∀ i, Fin (c i) → Fin (d i) → F))
    (A : I → AbelianVariety F) (Bfac : I → AbelianVariety k)
    (iso : ∀ i, (A i).variety ≅ ambientBase (Bfac i).variety F)
    [∀ i, IsMonHom (iso i).hom] [∀ i, IsMonHom (iso i).inv]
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
set_option maxHeartbeats 6000000 in
theorem sectionTwelveBothSplitChartJoin {S L : Type} [CommRing S] [IsDomain S] [Algebra F S]
    [NontriviallyNormedField L] [Algebra F L] (x : S →ₐ[F] L)
    (hk : Algebra.trdeg F (FractionRing S) ≤ 1)
    (t : S) (ht : Transcendental F (x t)) (w : S) (hw : w ≠ 0) :
    let O := PrimeSpectrum.basicOpen w
    letI : Algebra F Γ(Spec (.of S), O) := sectionAlgebra (A := Over.mk (chartBase F S)) O
    letI := basicOpenDomain w hw
    let K := FractionRing Γ(Spec (.of S), O)
    chartBothStatement.{_,_,us,ut,ud} F k K V I := by
  let O := PrimeSpectrum.basicOpen w
  letI : Algebra F Γ(Spec (.of S), O) := sectionAlgebra (A := Over.mk (chartBase F S)) O
  letI := basicOpenDomain w hw
  classical
  change chartBothStatement.{_,_,us,ut,ud} F k (FractionRing Γ(Spec (.of S), O)) V I
  intro pull n d c m hn σ τ hσ hτ J A Bfac iso mi mj Cfac hgfac D hd ad R W W'
  choose a₀ T hT using fun i =>
    fieldLieSplit (A i) (Bfac i) (iso i) (Cfac i) (hgfac i) (sigmaMilneFiniteFlat (A i)) (R i) (W i)
  let a := fun j : Σ i, σ i => a₀ j.1 j.2
  refine ⟨a,T,fun j => hT j.1 j.2,?_⟩
  exact sectionTwelveSecondSplitN7 (F:=F) (k:=k) (I:=I) (V:=V) x hk t ht w hw
    pull n d c m σ τ a T J A Bfac iso Cfac hgfac D R W W' (fun j => hT j.1 j.2)
#print axioms sectionTwelveBothSplitChartJoin
end Q484.Curve

