import Q484.CrystalFull.JetManyFramesIntrinsic
import Q484.CrystalFull.TransportShortNormalized
import Q484.CrystalFull.TransportActualFiber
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

theorem transportCrystalPowers {A B W : WeierstrassCurve Ball}
    [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
    (hv : ¬ IsUnit (ℓ:Ball)) (k : TraceFrobRelated ℓ r W W)
    (U : Matrix (Fin 2) (Fin 2) K) (hu : U * (k.matrix hv).map emb = 1)
    (C : Matrix (Fin 2) (Fin 2) K) (m : ℕ)
    (a : TraceFrobRelated ℓ (r*m) A W) (b : TraceFrobRelated ℓ (r*m) B W)
    (ha : IsUnit ((a.matrix hv).map emb))
    (e : (a.matrix hv).map emb * traceGauge (-transportShortEntry A) * C =
      (b.matrix hv).map emb * traceGauge (-transportShortEntry B)) :
    ∀ᶠ n : ℕ in atTop, ∃ l : TraceFrobRelated ℓ (r*n) A W,
      ∃ j : TraceFrobRelated ℓ (r*n) B W, IsUnit ((l.matrix hv).map emb) ∧
      (l.matrix hv).map emb * traceGauge (-transportShortEntry A) * C =
        (j.matrix hv).map emb * traceGauge (-transportShortEntry B) := by
  have hk : IsUnit ((k.matrix hv).map emb) := isUnit_of_mul_isUnit_right (show IsUnit (U * (k.matrix hv).map emb) by rw [hu]; exact isUnit_one)
  apply eventually_atTop.2
  refine ⟨m,?_⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact ⟨a,b,ha,e⟩
  | succ n _ ih =>
    obtain ⟨l,j,hl,hj⟩ := ih
    have l' : TraceFrobRelated ℓ (r*(n+1)) A W := by rw [Nat.mul_succ]; exact l.trans k
    have j' : TraceFrobRelated ℓ (r*(n+1)) B W := by rw [Nat.mul_succ]; exact j.trans k
    refine ⟨l',j',?_⟩
    rw [l.compose k l' hv (Nat.mul_succ _ _),j.compose k j' hv (Nat.mul_succ _ _),
      Matrix.map_mul,Matrix.map_mul]
    refine ⟨hk.mul hl,?_⟩
    rw [mul_assoc ((k.matrix hv).map emb),mul_assoc ((k.matrix hv).map emb),
      mul_assoc ((k.matrix hv).map emb),hj]

theorem transportLineCrystal
    (hq : 1 < ℓ^r) (hpow : ∀ x : R₀, x^(ℓ^r)-x ∈ Ideal.span {(ℓ:R₀)})
    (hx : ¬ IsUnit (ℓ:R₀))
    (hu : ¬ IsUnit (ℓ:MvPowerSeries (Fin 5) R₀)) (hball : ¬ IsUnit (ℓ:traceTransportBall K))
    (f : R₀ →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hℓ : 1 < (ℓ:ℝ)) (hπ : ‖(ℓ:K)‖ = 1/(ℓ:ℝ))
    (L : WeierstrassCurve R₀) [L.IsElliptic]
    (H H' : WeierstrassCurve (traceTransportBall K)) [H.IsElliptic] [H'.IsElliptic]
    (hs : H.map (residue _) = L.map ((residue Ball).comp (f.codRestrict Ball hf)))
    (ht : H'.map (residue _) = L.map ((residue Ball).comp (f.codRestrict Ball hf))) :
    let W := (jetModelUniversal L).map (traceIntegralConstant f hf)
    ∃ T : Matrix (Fin 2) (Fin 2) K, TransportLineIntrinsic H H' T ∧ (T⁻¹).det = 1 ∧
    ∀ᶠ n : ℕ in atTop, ∃ a : TraceFrobRelated ℓ (r*n) H W,
      ∃ b : TraceFrobRelated ℓ (r*n) H' W, IsUnit ((a.matrix hball).map emb) ∧
      (a.matrix hball).map emb * traceGauge (-transportShortEntry H) * T⁻¹ =
        (b.matrix hball).map emb * traceGauge (-transportShortEntry H') := by
  intro W
  obtain ⟨s,es,cs⟩ := transport_actual_fiber f hf L H hs
  obtain ⟨t,et,ct⟩ := transport_actual_fiber f hf L H' ht
  obtain ⟨P,B,p0,_,pb,_,ode,_,_,k,U,inv,_,spec⟩ :=
    transport_short_disk_normalized (jetModelUniversal L) hq hpow hx hu hball f hf inj hℓ hπ
  have line := jetManyFrames_intrinsic hq hpow hx hu hball f hf inj hℓ hπ L H H' s t cs ct P B pb p0 ode
  subst H
  subst H'
  obtain ⟨_,_,hc,det,_,_,n,a,b,ha,_,_,eq⟩ := spec s t
  refine ⟨_,line,?_,?_⟩
  · rw [← hc]; exact det
  · rw [← hc]
    exact transportCrystalPowers hball k U inv _ n a b ha eq
#print axioms transportLineCrystal
end Q484.CrystalFull
