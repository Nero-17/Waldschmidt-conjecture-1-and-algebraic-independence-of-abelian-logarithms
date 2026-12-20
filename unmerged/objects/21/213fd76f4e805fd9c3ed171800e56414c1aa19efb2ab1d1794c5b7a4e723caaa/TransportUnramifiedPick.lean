import Q484.CrystalFull.TransportUnramifiedBall
import Q484.CrystalFull.TransportUnramifiedMarked
import Q484.CrystalFull.TransportVerticalUniversal
namespace Q484.Crystal
open IsLocalRing MvPowerSeries
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency true

theorem transport_pick_local {A k : Type} [CommRing A] [Field k]
    (δ : A →+* k) (sur : Function.Surjective δ)
    (h : RingHom.ker δ ≤ Ideal.jacobson (⊥ : Ideal A)) : IsLocalHom δ := by
  letI := isLocalHom_of_le_jacobson h
  constructor
  intro x hx
  apply isUnit_of_map_unit (Ideal.Quotient.mk (RingHom.ker δ))
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hx
  obtain ⟨z,rfl⟩ := sur y
  apply isUnit_iff_exists_inv.mpr
  refine ⟨Ideal.Quotient.mk _ z,?_⟩
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (RingHom.ker δ)), Ideal.Quotient.eq]
  rw [RingHom.mem_ker,map_sub,map_mul,hy,map_one,sub_self]

theorem transport_unramified_pick {p : ℕ} [Fact p.Prime]
    {K : Type} [NormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedAlgebra ℚ_[p] K]
    (hπ : ‖(p:K)‖ = 1/(p:ℝ))
    (k : Subfield (ResidueField (traceTransportBall K))) [Finite k] [CharP k p]
    (E : WeierstrassCurve k) [E.IsElliptic] :
    letI := transport_ball_algebra p K
    ∃ S : Subalgebra ℤ_[p] (traceTransportBall K), Module.Finite ℤ_[p] S ∧
      Module.Free ℤ_[p] S ∧ IsAdicComplete (Ideal.span {(p:S)}) S ∧
      ∃ δ : S →+* k, Function.Surjective δ ∧ RingHom.ker δ = Ideal.span {(p:S)} ∧
        (∀ z, k.subtype (δ z) = residue (traceTransportBall K) z.val) ∧
      ∃ J : WeierstrassCurve S, J.map δ = E ∧ J.IsElliptic ∧
      ∃ r : ℕ, Nat.card k = p^r ∧ 1 < p^r ∧
      (∀ x : S, x^(p^r)-x ∈ Ideal.span {(p:S)}) ∧ ¬ IsUnit (p:S) ∧
      IsAdicComplete (Ideal.span {(p:MvPowerSeries (Fin 5) S)}) (MvPowerSeries (Fin 5) S) ∧
      ¬ IsUnit (p:MvPowerSeries (Fin 5) S) ∧ ¬ IsUnit (p:traceTransportBall K) ∧
      (∀ x, ‖((traceTransportBall K).subtype.comp S.val.toRingHom) x‖ ≤ 1) ∧
      Function.Injective ((traceTransportBall K).subtype.comp S.val.toRingHom) ∧ 1 < (p:ℝ) := by
  letI := transport_ball_algebra p K
  obtain ⟨S,fin,fr,comp,δ,sur,ker,red⟩ := transport_unramified_ball p K k
  letI := transport_pick_local δ sur (ker ▸ IsAdicComplete.le_jacobson (Ideal.span {(p:S)}))
  obtain ⟨a,ha⟩ := sur E.a₁
  obtain ⟨b,hb⟩ := sur E.a₂
  obtain ⟨c,hc⟩ := sur E.a₃
  obtain ⟨d,hd⟩ := sur E.a₄
  obtain ⟨e,he⟩ := sur E.a₆
  let J : WeierstrassCurve S := ⟨a,b,c,d,e⟩
  have hJ : J.map δ = E := WeierstrassCurve.ext_iff.mpr ⟨ha,hb,hc,hd,he⟩
  exact ⟨S,fin,fr,comp,δ,sur,ker,red,J,hJ,(transport_vertical_universal δ E J hJ).1,
    transport_unramified_marked δ ker S.val.toRingHom Subtype.val_injective hπ⟩
#print axioms transport_unramified_pick
end Q484.Crystal
