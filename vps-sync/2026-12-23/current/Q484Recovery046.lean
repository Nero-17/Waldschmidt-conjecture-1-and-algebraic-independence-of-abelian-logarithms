import Q484.CrystalFull.TransportIntegralLineAction
import Q484.Crystal.PDAwayGen
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull WeierstrassCurve
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000


theorem recovery046Cover {k : Type} [Field k] (D : WeierstrassCurve.Affine k) [D.IsElliptic] :
    (PrimeSpectrum.basicOpen (pdFx D) : Set (PrimeSpectrum D.CoordinateRing)) ∪
      (PrimeSpectrum.basicOpen (pdFy D) : Set (PrimeSpectrum D.CoordinateRing)) = Set.univ := by
  refine Set.eq_univ_of_forall fun P => ?_
  change pdFx D ∉ P.asIdeal ∨ pdFy D ∉ P.asIdeal
  by_cases hx : pdFx D ∈ P.asIdeal
  · right
    intro hy
    obtain ⟨u,v,h⟩ := pdPartialsCoprime D
    have h1 := P.asIdeal.add_mem (P.asIdeal.mul_mem_left u hx) (P.asIdeal.mul_mem_left v hy)
    rw [h] at h1
    exact P.isPrime.ne_top ((Ideal.eq_top_iff_one P.asIdeal).mpr h1)
  · exact Or.inl hx

theorem recovery046U15
    (hπ : ‖(p:K)‖ = 1/(p:ℝ))
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F)
    [CharP (ResidueField O) p] [Algebra (ZMod p) (ResidueField O)]
    [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    [IsLocalHom α] [DecidableEq (ResidueField O)] [Infinite (ResidueField O)]
    (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic]
    (ψ : AddMonoid.End Y.toAffine.Point) (rat : TraceRationalMap ψ) (ne : ψ ≠ 0)
    {L M : IntermediateField ℚ F}
    {V : WeierstrassCurve (integralPart O.toSubring L)}
    {v : VariableChange (integralPart O.toSubring L)}
    {Q d : (Matrix (Fin 2) (Fin 2) M)ˣ}
    (left : TransportIntegralLine O L M Y ψ V v Q d) :
    (let j := (integralPart O.toSubring L).subtype
     let E := (V.map j).map (algebraMap O F)
     ∃ (good : V.IsElliptic) (D : WeierstrassCurve (ResidueField O)) (hd : D.IsElliptic),
       letI := good
       letI := hd
       ∃ (a : AddMonoid.End E.toAffine.Point)
         (U : Bool × Bool → MvPolynomial Bool (integralPart O.toSubring L))
         (red : E.toAffine.Point →+ D.toAffine.Point) (f : D.toAffine.Point ≃+ Y.toAffine.Point),
         (V.map j).map (residue O) = D ∧ (v.map j).map (residue O) • D = Y ∧
         represents E (MvPolynomial.map (O.toSubring.subtype.comp j) ∘ U) a ∧
         LiftShortAction E a (Q.val.map M.val) ∧ Function.Surjective red ∧
         TracePointResidue (B := ↥O) O.toSubring.subtype (residue O) E D red ∧
         (∀ x, f (red (a x)) = ψ (f (red x))) ∧
         (PrimeSpectrum.basicOpen (pdFx D.toAffine) : Set (PrimeSpectrum D.toAffine.CoordinateRing)) ∪
           (PrimeSpectrum.basicOpen (pdFy D.toAffine) : Set (PrimeSpectrum D.toAffine.CoordinateRing)) = Set.univ) ∧
    (let j := (integralPart O.toSubring L).subtype
     let H := (v.map j • V.map j).map α
     ∀ Z : WeierstrassCurve (traceTransportBall K), [Z.IsElliptic] →
      Z.map (residue _) = H.map (residue _) →
      ∃ A : Matrix (Fin 2) (Fin 2) K, ∀ {L' M' : IntermediateField ℚ F}
        {V' : WeierstrassCurve (integralPart O.toSubring L')}
        {v' : VariableChange (integralPart O.toSubring L')}
        {Q' d' : (Matrix (Fin 2) (Fin 2) M')ˣ},
        TransportIntegralLine O L' M' Y ψ V' v' Q' d' →
        let j' := (integralPart O.toSubring L').subtype
        let H' := (v'.map j' • V'.map j').map α
        ∃ C : Matrix (Fin 2) (Fin 2) K, TransportLineIntrinsic Z H' C ∧
          C.det = 1 ∧ ((d' * Q' * d'⁻¹).val.map M'.val).map ι * C = C * A ∧
          C⁻¹ * ((d' * Q' * d'⁻¹).val.map M'.val).map ι * C = A) := by
  constructor
  case right =>
    intro j H Z inst hZ
    letI := inst
    obtain ⟨A,hA⟩ := transport_integral_line_action hπ O ι α hvα Y ψ rat ne left Z hZ
    refine ⟨A, ?_⟩
    intro L' M' V' v' Q' d' right j' H'
    obtain ⟨C,hC,det,eq⟩ := hA right
    refine ⟨C,hC,det,eq,?_⟩
    rw [Matrix.mul_assoc, eq, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul C
      (by rw [det]; exact isUnit_one), Matrix.one_mul]
  obtain ⟨good,D,hd,a,U,red,f,he,hv,_,hu,_,act,sur,tr,comm,_⟩ := left
  letI := good
  letI := hd
  exact ⟨good,D,hd,a,U,red,f,he,hv,hu,act,sur,tr,fun x => by simpa using comm 1 x,
    recovery046Cover D.toAffine⟩

#print axioms recovery046U15
end Q484.Crystal
