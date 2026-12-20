import Q484.CrystalFull.Descend72FamilyChosen34
import Q484.CrystalFull.Descend72ObstructionCard34
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem descend72FamilyCard38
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
      ∃ tr norm rem : ℤ, tr ^ 2 < 4 * norm ∧
      ∀ m : ℤ, m ≡ rem [ZMOD (p : ℤ)] → 0 < m ^ 2 + tr * m + norm →
      m ^ 2 + tr * m + norm ≡ rem ^ 2 + tr * rem + norm [ZMOD (p : ℤ)] →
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
    (L H : Type) [Field L] [Ring H]
    (f : PowerSeries (ResidueField A) →+* L)
    (E : WeierstrassCurve L)
    (hE : ((sliceLine (T.map (residue A)) l).map Polynomial.coeToPowerSeries.ringHom).map f = E)
    (Hom : WeierstrassCurve L → Type) (deg : ∀ U, Hom U → ℤ)
    (post : ∀ U (e : VariableChange L), Hom U → Hom (e • U))
    (iso_degree : ∀ U e q, deg (e • U) (post U e q) = deg U q)
    (act : H → Hom E) (full : Function.Surjective act)
    (scalar : ∀ x : H, ∃ m : ℤ, x = (m : H))
    (square : ∀ m : ℤ, deg E (act (m : H)) = m ^ 2)
    (q : Hom ((W.map (PowerSeries.map (residue A))).map f))
    {G Q S : Type} [AddGroup G] [AddGroup Q]
    (φ : G →+ Q) (b : Q)
    (hb : (φ ⁻¹' ({b} : Set Q)).Nonempty)
    (e : φ.ker ≃ S) (card : (Nat.card S : ℤ) = m ^ 2 + tr * m + norm)
    (hd : deg _ q = (Nat.card (φ ⁻¹' ({b} : Set Q)) : ℤ))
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
  apply descend72FamilyChosen34 hπ O ι α hvα C hb t compat basis g cm τ te _ L₀ Y β rat ns
  intro Z hZ a ra na P consume
  obtain ⟨tr,norm,rem,h,build⟩ := slices Z a ra na
  obtain ⟨m,hm,pos,cong,avoid⟩ := descend72ObstructionCard34 p tr norm rem h
  apply build m hm pos cong P
  intro A D ringA localA completeA normD completeD algDJ ultraJ completeJ localT j hr hC i hi T base W l he ht
  intro L H fieldL ringH f E hE Hom deg post iso_degree act full scalar square q
  intro G Q S groupG groupQ φ b hit e card hd family
  exact consume A D j hr hC i hi T base W l he ht
    (avoid T W l f E hE Hom deg post iso_degree act full scalar square q φ b hit e card hd)
    m family

#print axioms descend72FamilyCard38
end Q484.Crystal
