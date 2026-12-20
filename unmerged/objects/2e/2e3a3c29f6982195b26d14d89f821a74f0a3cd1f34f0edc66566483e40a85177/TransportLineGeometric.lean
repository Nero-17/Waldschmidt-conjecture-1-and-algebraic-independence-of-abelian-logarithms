import Q484.CrystalFull.TransportArrowGeometric
import Q484.CrystalFull.TransportLineFunctor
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

theorem transportLineGeometric [NormedAlgebra ℚ_[ℓ] K] [FiniteDimensional ℚ_[ℓ] K]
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
      let Q := Ideal.Quotient.mk (Ideal.span {(ℓ:Ball)})
      ∀ (hp : (ℓ : Ball ⧸ Ideal.span {(ℓ:Ball)}) = 0)
        (ρ : (Ball ⧸ Ideal.span {(ℓ:Ball)}) →+* ResidueField Ball)
        (σ : ResidueField Ball →+* (Ball ⧸ Ideal.span {(ℓ:Ball)}))
        (_ : ∀ x, ρ (Q x) = residue Ball x)
        (_ : ∀ x, σ (ρ x) = x ^ (ℓ^(r*m)))
        (_ : ∀ x, σ (residue Ball ((f.codRestrict Ball hf) x)) = Q ((f.codRestrict Ball hf) x)),
      ∀ (l : TraceFrobRelated ℓ (r*m) A W) (j : TraceFrobRelated ℓ (r*m) B W)
        (k : TraceFrobRelated ℓ (r*m) C Z) (t : TraceFrobRelated ℓ (r*m) D Z) (n : ℕ),
      let π := Ideal.Quotient.mk ((Ideal.span {(ℓ:Ball)})^(n+1))
      TransportArrowCrys ((l.matrix hball).map π) ((j.matrix hball).map π)
        ((k.matrix hball).map π) ((t.matrix hball).map π) (X.map π) (Y.map π)) →
    traceGauge (transportShortEntry D) * Y.map emb * traceGauge (-transportShortEntry B) * S =
      T * (traceGauge (transportShortEntry C) * X.map emb * traceGauge (-transportShortEntry A)) := by
  intro W Z S T hs ht X Y sq
  apply transportLineFunctor hq hpow hx hu hball f hf inj hℓ hπ L M A B C D ha hb hc hd S T hs ht X Y
  let Q := Ideal.Quotient.mk (Ideal.span {(ℓ:Ball)})
  have hp : (ℓ : Ball ⧸ Ideal.span {(ℓ:Ball)}) = 0 := by
    rw [← map_natCast Q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨ρ,hρ,hfac⟩ := transportArrowFiniteFactor K hq
  filter_upwards [sq,hfac] with m hsq hm
  obtain ⟨σ,hσ⟩ := hm
  apply hsq hp ρ σ hρ hσ
  intro x
  let g := Q.comp (f.codRestrict Ball hf)
  have eq : g x ^ (ℓ^r) = g x := by
    obtain ⟨a,ha'⟩ := Ideal.mem_span_singleton.mp (hpow x)
    rw [← map_pow,← sub_eq_zero,← map_sub,ha',map_mul,map_natCast,hp,zero_mul]
  rw [← hρ,hσ,pow_mul]
  change g x ^ ((ℓ^r)^m) = g x
  clear hsq hσ
  induction m with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_mul,ih,eq]
#print axioms transportLineGeometric
end Q484.CrystalFull
