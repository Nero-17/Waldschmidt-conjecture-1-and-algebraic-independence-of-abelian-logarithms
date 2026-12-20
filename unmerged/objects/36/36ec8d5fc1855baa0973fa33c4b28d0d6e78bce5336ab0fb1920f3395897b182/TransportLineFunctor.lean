import Q484.CrystalFull.TransportLineCrystal
import Q484.CrystalFull.TransportArrowCrys
open Filter IsLocalRing
namespace Q484.CrystalFull
open MvPowerSeries Matrix Q484.Crystal
variable {σ ι F R : Type*} [CommRing R] [Field F] [CharZero F]
    {K R₀ : Type} [CommRing R₀] [IsDomain R₀] [CharZero R₀] [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι]

    {ℓ r : ℕ} [Fact ℓ.Prime] [Algebra ℤ_[ℓ] R₀] [Algebra ℤ_[ℓ] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(ℓ:R₀)}) R₀]
    [IsAdicComplete (Ideal.span {(ℓ:MvPowerSeries (Fin 5) R₀)}) (MvPowerSeries (Fin 5) R₀)]
    [IsAdicComplete (Ideal.span {(ℓ:traceTransportBall K)}) (traceTransportBall K)]
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000
set_option quotPrecheck false
local notation "Ball" => traceTransportBall K
local notation "emb" => (traceTransportBall K).subtype

theorem transportLineFunctor
    (hq : 1 < ℓ^r) (hpow : ∀ x : R₀, x^(ℓ^r)-x ∈ Ideal.span {(ℓ:R₀)})
    (hx : ¬ IsUnit (ℓ:R₀))
    (hu : ¬ IsUnit (ℓ:MvPowerSeries (Fin 5) R₀)) (hball : ¬ IsUnit (ℓ:traceTransportBall K))
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hℓ : 1 < (ℓ:ℝ)) (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L M : WeierstrassCurve R₀) [L.IsElliptic] [M.IsElliptic]
    (A B C D : WeierstrassCurve Ball) [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [D.IsElliptic]
    (ha : A.map (residue _) = L.map ((residue Ball).comp (f.codRestrict Ball hf)))
    (hb : B.map (residue _) = L.map ((residue Ball).comp (f.codRestrict Ball hf)))
    (hc : C.map (residue _) = M.map ((residue Ball).comp (f.codRestrict Ball hf)))
    (hd : D.map (residue _) = M.map ((residue Ball).comp (f.codRestrict Ball hf))) :
    let W := (jetModelUniversal L).map (traceIntegralConstant f hf)
    let Z := (jetModelUniversal M).map (traceIntegralConstant f hf)
    ∀ S T : Matrix (Fin 2) (Fin 2) K, TransportLineIntrinsic A B S → TransportLineIntrinsic C D T →
    ∀ X Y : Matrix (Fin 2) (Fin 2) Ball,
    (∀ᶠ m : ℕ in atTop,
      ∀ (l : TraceFrobRelated ℓ (r*m) A W) (j : TraceFrobRelated ℓ (r*m) B W)
        (k : TraceFrobRelated ℓ (r*m) C Z) (t : TraceFrobRelated ℓ (r*m) D Z) (n : ℕ),
      let π := Ideal.Quotient.mk ((Ideal.span {(ℓ:Ball)})^(n+1))
      TransportArrowCrys ((l.matrix hball).map π) ((j.matrix hball).map π)
        ((k.matrix hball).map π) ((t.matrix hball).map π) (X.map π) (Y.map π)) →
    traceGauge (transportShortEntry D) * Y.map emb * traceGauge (-transportShortEntry B) * S =
      T * (traceGauge (transportShortEntry C) * X.map emb * traceGauge (-transportShortEntry A)) := by
  intro W Z S T hs ht X Y sq
  obtain ⟨S',hs',ds,src⟩ := transportLineCrystal hq hpow hx hu hball f hf inj hℓ hπ L A B ha hb
  obtain ⟨T',ht',dt,tgt⟩ := transportLineCrystal hq hpow hx hu hball f hf inj hℓ hπ M C D hc hd
  have nz : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  have sm : ‖(ℓ : K)‖ < 1 := by rw [hπ, div_lt_iff₀ (lt_trans zero_lt_one hℓ),one_mul]; exact hℓ
  rw [hs.unique hs' (ha.trans hb.symm) ℓ nz sm, ht.unique ht' (hc.trans hd.symm) ℓ nz sm]
  have unit (U : Matrix (Fin 2) (Fin 2) K) (h : (U⁻¹).det = 1) : IsUnit U := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, inv_eq_one] at h
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [h]; exact isUnit_one)
  exact transport_arrow_crys hball emb X Y S' T' _ _ _ _ (unit S' ds) (unit T' dt) src tgt sq

#print axioms transportLineFunctor
end Q484.CrystalFull


