import Q484.CrystalFull.TransportUnramifiedPick
import Q484.CrystalFull.JetModelBall
import Q484.CrystalFull.JetModelFive
namespace Q484.Katz
open IsLocalRing Q484.Crystal Q484.CrystalFull MvPowerSeries
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2400000
variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K]
    [Algebra (ZMod p) (ResidueField (traceTransportBall K))]

theorem entry77UnramifiedResidue (hπ : ‖(p:K)‖ = 1/(p:ℝ))
    (H : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic]
    (alg : ∀ i, IsAlgebraic (ZMod p) (residue (traceTransportBall K) (jetModelCoeffs H i))) :
    letI := transport_ball_algebra p K
    ∃ S : Subalgebra ℤ_[p] (traceTransportBall K),
    IsAdicComplete (Ideal.span {(p:S)}) S ∧
    ∃ r : ℕ, 1 < p^r ∧ (∀ x : S, x^(p^r)-x ∈ Ideal.span {(p:S)}) ∧ ¬ IsUnit (p:S) ∧
      IsAdicComplete (Ideal.span {(p:MvPowerSeries (Fin 5) S)}) (MvPowerSeries (Fin 5) S) ∧
      ¬ IsUnit (p:MvPowerSeries (Fin 5) S) ∧ ¬ IsUnit (p:traceTransportBall K) ∧
    ∃ k : Subfield (ResidueField (traceTransportBall K)), Finite k ∧ ∃ π : S →+* k, Function.Surjective π ∧ RingHom.ker π = Ideal.span {(p:S)} ∧ Nat.card k = p^r ∧ ∃ f : S →+* K, ∃ hf : ∀ x, ‖f x‖ ≤ 1, Function.Injective f ∧ 1 < (p:ℝ) ∧
    ∃ L : WeierstrassCurve S, L.IsElliptic ∧
      H.map (residue _) = L.map ((residue (traceTransportBall K)).comp (f.codRestrict (traceTransportBall K) hf)) ∧
      ∀ i, ‖(traceTransportBall K).subtype (jetModelCoeffs H i) - f (jetModelCoeffs L i)‖ < 1 := by
  classical
  letI := transport_ball_algebra p K
  let a := fun i => residue (traceTransportBall K) (jetModelCoeffs H i)
  let t := Finset.univ.image a
  let M := IntermediateField.adjoin (ZMod p) (↑t : Set (ResidueField (traceTransportBall K)))
  have dim : FiniteDimensional (ZMod p) M := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact (alg i).isIntegral
  let k := M.toSubfield
  haveI : Finite k := show Finite M from Module.finite_of_finite (ZMod p)
  haveI : CharP k p := by
    let α := algebraMap (ZMod p) (ResidueField (traceTransportBall K))
    constructor
    intro n
    rw [← k.subtype.injective.eq_iff,map_zero,map_natCast,← map_natCast α,← map_zero α,
      α.injective.eq_iff,CharP.cast_eq_zero_iff (ZMod p) p]
  let b : Fin 5 → k := fun i => ⟨a i, by change a i ∈ M; apply IntermediateField.subset_adjoin; exact Finset.mem_image_of_mem a (Finset.mem_univ i)⟩
  let E : WeierstrassCurve k := ⟨b 0,b 1,b 2,b 3,b 4⟩
  have hE : E.map k.subtype = H.map (residue _) := rfl
  haveI : E.IsElliptic := by
    constructor
    apply isUnit_of_map_unit k.subtype
    rw [← WeierstrassCurve.map_Δ,hE]
    exact WeierstrassCurve.isUnit_Δ _
  obtain ⟨S,_,_,comp,γ,sur,ker,red,L,hL,good,r,card,hq,hpow,hx,cm,hu,hb,hf,inj,hℓ⟩ :=
    transport_unramified_pick hπ k E
  let f := (traceTransportBall K).subtype.comp S.val.toRingHom
  have align : H.map (residue _) = L.map ((residue (traceTransportBall K)).comp (f.codRestrict (traceTransportBall K) hf)) := by
    have eq : (residue (traceTransportBall K)).comp (f.codRestrict (traceTransportBall K) hf) =
        k.subtype.comp γ := RingHom.ext fun z => (red z).symm
    rw [eq,← WeierstrassCurve.map_map,hL,hE]
  refine ⟨S,comp,r,hq,hpow,hx,cm,hu,hb,k,inferInstance,γ,sur,ker,card,f,hf,inj,hℓ,L,good,align,?_⟩
  intro i
  apply (jetModelBall_residue_eq_iff (jetModelCoeffs H i) ((f.codRestrict (traceTransportBall K) hf) (jetModelCoeffs L i))).mp
  have eq := congrArg (fun W => jetModelCoeffs W i) align
  fin_cases i <;> exact eq

#print axioms entry77UnramifiedResidue
end Q484.Katz



