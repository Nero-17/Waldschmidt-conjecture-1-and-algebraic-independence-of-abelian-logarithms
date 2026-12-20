import Q484.CrystalFull.Descend72ChosenQuotient32
import Q484.CrystalFull.Descend72FamilySquare33

namespace Q484.CrystalFull
open CategoryTheory.Limits CategoryTheory AlgebraicGeometry Q484.Crystal
def descend72LocalGeometry34 {L k : Type} [Field L] [DecidableEq L]
    [Field k] [DecidableEq k]
    (C : ValuationSubring L) (t : C →+* k)
    (Y : WeierstrassCurve k) [Y.IsElliptic] (α : AddMonoid.End Y.toAffine.Point)
    (U N : WeierstrassCurve C) [U.IsElliptic] [N.IsElliptic]
    (sy : U.map t = Y) (sd : N.map t = Y) (n : ℤ) : Prop :=
  ∀ P : Prop, (∀
    (X T : Scheme.{0}) (j : Spec (.of U.toAffine.CoordinateRing) ⟶ X)
    (l : Spec (.of N.toAffine.CoordinateRing) ⟶ T) [IsOpenImmersion j] [IsOpenImmersion l]
    (m : X ⟶ T) (b : T ⟶ Spec (.of ↥C))
    (hj : j ≫ m ≫ b = Spec.map (CommRingCat.ofHom (algebraMap C U.toAffine.CoordinateRing)))
    (hl : l ≫ b = Spec.map (CommRingCat.ofHom (algebraMap C N.toAffine.CoordinateRing)))
    (o : Spec (.of ↥C) ⟶ X) (o' : Spec (.of ↥C) ⟶ T)
    (ho : Disjoint (Set.range o) (Set.range j))
    (ho' : Disjoint (Set.range o') (Set.range l))
    [IsClosedImmersion o'] (cover : Set.range o' ∪ Set.range l = Set.univ)
    (sectionO : o' ≫ b = 𝟙 _) (zero : o ≫ m = o')
    (μ : pullback (m ≫ b) (m ≫ b) ⟶ X) (ν : pullback b b ⟶ T)
    (add : ∀ (Z : Scheme.{0}) (P Q : Z ⟶ X), P ≫ m ≫ b = Q ≫ m ≫ b →
      ∃ (W : Scheme.{0}) (e : W ⟶ Z), Epi e ∧
        e ≫ traceCurveAddition (m ≫ b) μ P Q ≫ m =
          e ≫ traceCurveAddition b ν (P ≫ m) (Q ≫ m))
    (source : ∀ P Q,
      (traceCanonicalChart C.toSubring.subtype U.toAffine j (U.map C.toSubring.subtype) rfl o ho).point (P+Q) =
        traceCurveAddition (m ≫ b) μ
          ((traceCanonicalChart C.toSubring.subtype U.toAffine j (U.map C.toSubring.subtype) rfl o ho).point P)
          ((traceCanonicalChart C.toSubring.subtype U.toAffine j (U.map C.toSubring.subtype) rfl o ho).point Q))
    (target : ∀ P Q,
      (traceCanonicalChart C.toSubring.subtype N.toAffine l (N.map C.toSubring.subtype) rfl o' ho').point (P+Q) =
        traceCurveAddition b ν
          ((traceCanonicalChart C.toSubring.subtype N.toAffine l (N.map C.toSubring.subtype) rfl o' ho').point P)
          ((traceCanonicalChart C.toSubring.subtype N.toAffine l (N.map C.toSubring.subtype) rfl o' ho').point Q))
    (spec : ∀ P, (traceCanonicalChart t U.toAffine j Y sy.symm o ho).point P ≫ m =
      (traceCanonicalChart t N.toAffine l Y sd.symm o' ho').point (α P + n • P)), P) → P
end Q484.CrystalFull

namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem descend72FamilyChosen34
    (hπ : ‖(p:K)‖ = 1/(p:ℝ))
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
    (O : ValuationSubring F)
    [CharP (ResidueField O) p] [Algebra (ZMod p) (ResidueField O)]
    [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    [IsLocalHom α] [DecidableEq (ResidueField O)] [Infinite (ResidueField O)]
    {J : Type} [NormedField J] [CharZero J] [IsAlgClosed J] [DecidableEq J] [Algebra F J]
    (C : ValuationSubring J)
    (hb : O = C.comap (algebraMap F J)) 
    
    (t : C →+* ResidueField O)
    (compat : ∀ a : O, t ⟨algebraMap F J (a : F),by
        exact (congrArg (fun D : ValuationSubring F => (a : F) ∈ D) hb).mp a.property⟩ = residue O a)
    (basis : Deuring72MilneBasis.{0} 0)
    [DecidableEq ℂ] (g : J ≃+* ℂ)
    (cm : ∀ (E : WeierstrassCurve ℂ) [E.IsElliptic] (a : AddMonoid.End E.toAffine.Point),
      TraceRationalMap a → (∀ m : ℤ, a ≠ (m : AddMonoid.End E.toAffine.Point)) →
        IsAlgebraic ℚ E.j)
    (τ : ResidueField C ≃+* ResidueField O) (te : t = τ.toRingHom.comp (residue C))
    (slices : ∀ (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic]
      (a : AddMonoid.End Y.toAffine.Point), TraceRationalMap a →
      (∀ n : ℤ, a ≠ (n : AddMonoid.End Y.toAffine.Point)) →
      ∀ P : Prop, (∀ (A D : Type) [CommRing A] [IsLocalRing A]
        [IsAdicComplete (maximalIdeal A) A] [NontriviallyNormedField D] [CompleteSpace D]
        [NormedAlgebra D J] [IsUltrametricDist J] [CompleteSpace J]
        [IsLocalHom t] (j : A →+* D)
        (hr : ∀ b, residue A b = 0 → ‖algebraMap D J (j b)‖ < 1)
        (hC : ∀ x : J, x ∈ C ↔ ‖x‖ ≤ 1)
        (i : A →+* C) (hi : ∀ b : A, (i b : J) = algebraMap D J (j b))
        (T : WeierstrassCurve A)
    (base : T.map (t.comp i) = Y)
    (W : WeierstrassCurve (PowerSeries A)) (l : Fin 5)
    (he : W.map (residue _) = (T.map PowerSeries.C).map (residue _))
    (ht : ∀ w : Fin 4 → ResidueField A,
      (∀ j : Fin 5, j ≠ l → sliceTangent (T.map (residue A)) w j = 0) → w = 0)
    (obstruction : ∀ v : Fin 5 → PowerSeries (ResidueField A),
      (∀ j, PowerSeries.constantCoeff (v j) = 0) →
      ∀ hu : IsUnit (1 + v 0), sliceChange v hu • W.map (PowerSeries.map (residue A)) =
        sliceShift ((T.map PowerSeries.C).map (PowerSeries.map (residue A))) l PowerSeries.X → False) 
        (m : ℤ)
    (family : ∀ (f : PowerSeries A →+* C) [IsLocalHom f],
      (∀ b : A, f (PowerSeries.C b) = i b) →
      ∀ (U N : WeierstrassCurve C) [U.IsElliptic] [N.IsElliptic],
      U = sliceShift (T.map i) l (f PowerSeries.X) → N = W.map f →
      ∀ (sy : U.map t = Y) (sd : N.map t = Y),
        descend72LocalGeometry34 C t Y a U N sy sd m), P) → P)
    {I : Type*} [Finite I] (L₀ : IntermediateField ℚ F) [FiniteDimensional ℚ L₀]
    (Y : I → WeierstrassCurve (ResidueField O)) [∀ i, (Y i).IsElliptic]
    (β : ∀ i, AddMonoid.End (Y i).toAffine.Point)
    (rat : ∀ i, TraceRationalMap (β i))
    (ns : ∀ i (n : ℤ), β i ≠ (n : AddMonoid.End (Y i).toAffine.Point)) :
    ∃ L : IntermediateField ℚ F, FiniteDimensional ℚ L ∧ L₀ ≤ L ∧
    ∃ M : IntermediateField ℚ F, FiniteDimensional ℚ M ∧ L ≤ M ∧
    ∃ (V : I → WeierstrassCurve (integralPart O.toSubring L))
      (v : I → VariableChange (integralPart O.toSubring L))
      (Q d : I → (Matrix (Fin 2) (Fin 2) M)ˣ),
      ∀ i, TransportIntegralLine O L M (Y i) (β i) (V i) (v i) (Q i) (d i) ∧
        ∀ Z : WeierstrassCurve (traceTransportBall K), [Z.IsElliptic] →
          Z.map (residue _) = (Y i).map (ResidueField.map α) →
          ∃! A, TransportIntegralAction O ι α (Y i) (β i) Z A := by
  apply descend72ChosenQuotient32 hπ O ι α hvα C hb t compat basis g cm τ te _ L₀ Y β rat ns
  intro Z hZ a ra na P consume
  apply slices Z a ra na P
  intro A D ringA localA completeA normD completeD algDJ ultraJ completeJ localT j hr hC i hi T base W l he ht obstruction m family
  apply consume A D j hr hC i hi T base W l he ht obstruction m
  intro f hf hc U N hU hN hs hn sy sd
  letI : IsAlgClosed (ResidueField O) := trace_residue_closed O
  apply family f hc U N hs hn sy sd
  intro X V jU jN openU openN φ b hj hl o o' ho ho' closedO cover sectionO zero μ ν add source target spec
  exact descend72FamilySquare33 C t τ te Z a U sy na N sd m jU jN φ b hj hl o o' ho ho'
    cover sectionO zero μ ν add source target spec

#print axioms descend72FamilyChosen34
end Q484.Crystal
