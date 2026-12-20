import Q484.CrystalFull.Descend72SliceChosen23
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem descend72ChosenQuotient32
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
      U.map t = Y → N.map t = Y →
          ∃ q : (U.map C.toSubring.subtype).toAffine.Point →+ (N.map C.toSubring.subtype).toAffine.Point,
          TraceRationalMap q ∧
          ∃ (u : (U.map C.toSubring.subtype).toAffine.Point →+ Y.toAffine.Point)
            (r : (N.map C.toSubring.subtype).toAffine.Point →+ Y.toAffine.Point),
            TracePointResidue (B := ↥C) C.toSubring.subtype t (U.map C.toSubring.subtype) Y u ∧
            TracePointResidue (B := ↥C) C.toSubring.subtype t (N.map C.toSubring.subtype) Y r ∧
            ∀ x, r (q x) = a (u x) + m • u x), P) → P)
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
  apply descend72QuotientN7 hπ O ι α hvα C hb t compat basis g cm τ te _ L₀ Y β rat ns
  intro Z hZ a ra na
  apply slices Z a ra na
  intro A D ringA localA completeA normD completeD algDJ ultraJ completeJ localT j hr hC i hi T base W l he ht obstruction m family
  obtain ⟨U,N,hu,hn,sy,sd,w,q,hw,hwN,rq,act⟩ :=
    descend72SliceChosen23 j hr C hC τ t te i hi T Z base W l he ht obstruction a m family
  exact ⟨U,N,hu,hn,sy,sd,w,m,q,hw,hwN,rq,act⟩
#print axioms descend72ChosenQuotient32
end Q484.Crystal
