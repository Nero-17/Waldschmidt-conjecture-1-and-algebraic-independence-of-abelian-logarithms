import Q484.CrystalFull.TransportLineDiagonal
import Q484.CrystalFull.TransportLiftLineMarked
namespace Q484.Crystal
open Q484.CrystalFull IsLocalRing WeierstrassCurve
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
variable {F : Type} [Field F] [CharZero F] [DecidableEq F]
    (O : ValuationSubring F) [DecidableEq (ResidueField O)]

def TransportIntegralLine (L M : IntermediateField ℚ F)
    (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic] (ψ : AddMonoid.End Y.toAffine.Point)
    (V : WeierstrassCurve (integralPart O.toSubring L))
    (v : VariableChange (integralPart O.toSubring L))
    (Q d : (Matrix (Fin 2) (Fin 2) M)ˣ) : Prop :=
  let j := (integralPart O.toSubring L).subtype
  let H := V.map j
  let E := H.map (algebraMap O F)
  let w := (v.map j).map (algebraMap O F)
  ∃ (good : V.IsElliptic) (D : WeierstrassCurve (ResidueField O)) (hd : D.IsElliptic),
    letI := good
    letI := hd
    ∃ (a : AddMonoid.End E.toAffine.Point)
      (U : Bool × Bool → MvPolynomial Bool (integralPart O.toSubring L))
      (red : E.toAffine.Point →+ D.toAffine.Point) (f : D.toAffine.Point ≃+ Y.toAffine.Point),
      H.map (residue O) = D ∧ (v.map j).map (residue O) • D = Y ∧
      (∀ x : D.toAffine.Point, x ≠ 0 →
        affineCoords Y.toAffine (f x) false = traceChangeX ((v.map j).map (residue O)) (affineCoords D.toAffine x false) ∧
        affineCoords Y.toAffine (f x) true = traceChangeY ((v.map j).map (residue O)) (affineCoords D.toAffine x false)
          (affineCoords D.toAffine x true)) ∧
      represents E (MvPolynomial.map (O.toSubring.subtype.comp j) ∘ U) a ∧
      (∀ n : ℤ, ∃ x, a x ≠ n • x) ∧ LiftShortAction E a (Q.val.map M.val) ∧
      Function.Surjective red ∧ TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E D red ∧
      (∀ n : ℕ, ∀ x, f (red ((a ^ n) x)) = (ψ ^ n) (f (red x))) ∧
      d.val.map M.val = !![(w.u:F),0;0,(↑w.u⁻¹:F)] ∧
      d.inv.map M.val = !![(↑w.u⁻¹:F),0;0,(w.u:F)]

theorem transport_integral_lines [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
    (p : ℕ) [Fact p.Prime] [CharP (ResidueField O) p] [Algebra (ZMod p) (ResidueField O)]
    (single : ∀ (k : IntermediateField (ZMod p) (ResidueField O)), Finite k →
      ∀ (V : WeierstrassCurve k), V.IsElliptic →
      ∀ (T : Bool × Bool → MvPolynomial Bool k)
        (Y : WeierstrassCurve (ResidueField O)) [h : Y.IsElliptic]
        (a : AddMonoid.End Y.toAffine.Point),
        V.map (algebraMap k (ResidueField O)) = Y → a ≠ 0 →
        represents Y (MvPolynomial.map (algebraMap k (ResidueField O)) ∘ T) a →
        AtSomePlace (K := F) p V T)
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
      ∀ i, TransportIntegralLine O L M (Y i) (β i) (V i) (v i) (Q i) (d i) := by
  obtain ⟨L,hL,inc,M,hM,le,data⟩ := simultaneous_short_actions_integral O p single L₀ Y β rat ns
  refine ⟨L,hL,inc,M,hM,le,?_⟩
  have each (i : I) : ∃ V v Q d, TransportIntegralLine O L M (Y i) (β i) V v Q d := by
    obtain ⟨V,U,good,D,hd,a,r,f,Q,e,rep,non,sur,spec,_,_,⟨v,hv,hf,_⟩,act,powers⟩ := data i
    obtain ⟨d,dd,di⟩ := transport_line_diagonal O le v
    exact ⟨V,v,Q,d,good,D,hd,a,U,r,f,e,hv,hf,rep,non,act,sur,spec,powers,dd,di⟩
  choose V v Q d h using each
  exact ⟨V,v,Q,d,h⟩
#print axioms transport_integral_lines
end Q484.Crystal

