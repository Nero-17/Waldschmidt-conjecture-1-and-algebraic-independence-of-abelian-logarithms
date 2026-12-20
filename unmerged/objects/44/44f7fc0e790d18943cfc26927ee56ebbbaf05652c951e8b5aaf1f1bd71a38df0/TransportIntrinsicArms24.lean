import Q484.CrystalFull.TransportIntrinsicGrow24
import Q484.CrystalFull.TransportIntrinsicUnit24
import Q484.CrystalFull.TransportTorsorGrow24
namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial Filter IsLocalRing
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
theorem transportIntrinsicArms24 {p r deg : ℕ} [Fact p.Prime]
    {K : Type} [NormedField K] [IsUltrametricDist K] [CharZero K] [CompleteSpace K]
    [Algebra ℤ_[p] (traceTransportBall K)]
    {O k : Type*} [CommRing O] [Field k] [Finite k]
    {ι₀ : Type*} [Finite ι₀] (π : O →+* k)
    (ker : RingHom.ker π = Ideal.span {(p:O)}) (card : Nat.card k = p^deg)
    (dvd : deg ∣ r) (hq : 1 < p^r) (f : O →+* traceTransportBall K)
    (u : ι₀ → Fin 4 → MvPolynomial (Fin 2) (traceTransportBall K))
    (v : Fin 4 → MvPolynomial (Fin 2) O)
    (h : ∀ a i, MvPolynomial.map (residue (traceTransportBall K)) (u a i) =
      MvPolynomial.map (residue (traceTransportBall K)) (MvPolynomial.map f (v i))) 
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]

    {A B C D : WeierstrassCurve (traceTransportBall K)}
    [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [D.IsElliptic]
    (i j : ι₀) (hv : ¬ IsUnit (p:traceTransportBall K))
    (hp : 1 < (p:ℝ)) (hπ : ‖(p:K)‖ = 1/(p:ℝ))
    (X Y : Matrix (Fin 2) (Fin 2) (traceTransportBall K)) (S T : Matrix (Fin 2) (Fin 2) K)
    {R₁ : Type} [CommRing R₁] [IsDomain R₁] [CharZero R₁] [Algebra ℤ_[p] R₁]
    [IsAdicComplete (Ideal.span {(p:R₁)}) R₁]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries (Fin 5) R₁)}) (MvPowerSeries (Fin 5) R₁)]
    (pow₁ : ∀ x : R₁, x^(p^r)-x ∈ Ideal.span {(p:R₁)})
    (hx₁ : ¬ IsUnit (p:R₁)) (hu₁ : ¬ IsUnit (p:MvPowerSeries (Fin 5) R₁))
    (f₁ : R₁ →+* K) (hf₁ : ∀ x, ‖f₁ x‖ ≤ 1) (inj₁ : Function.Injective f₁)
    (L₁ : WeierstrassCurve R₁) [L₁.IsElliptic]
    (hA : A.map (residue _) = L₁.map ((residue (traceTransportBall K)).comp (f₁.codRestrict (traceTransportBall K) hf₁)))
    (hB : B.map (residue _) = L₁.map ((residue (traceTransportBall K)).comp (f₁.codRestrict (traceTransportBall K) hf₁)))
    (hS : TransportLineIntrinsic A B S)
    {R₂ : Type} [CommRing R₂] [IsDomain R₂] [CharZero R₂] [Algebra ℤ_[p] R₂]
    [IsAdicComplete (Ideal.span {(p:R₂)}) R₂]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries (Fin 5) R₂)}) (MvPowerSeries (Fin 5) R₂)]
    (pow₂ : ∀ x : R₂, x^(p^r)-x ∈ Ideal.span {(p:R₂)})
    (hx₂ : ¬ IsUnit (p:R₂)) (hu₂ : ¬ IsUnit (p:MvPowerSeries (Fin 5) R₂))
    (f₂ : R₂ →+* K) (hf₂ : ∀ x, ‖f₂ x‖ ≤ 1) (inj₂ : Function.Injective f₂)
    (L₂ : WeierstrassCurve R₂) [L₂.IsElliptic]
    (hC : C.map (residue _) = L₂.map ((residue (traceTransportBall K)).comp (f₂.codRestrict (traceTransportBall K) hf₂)))
    (hD : D.map (residue _) = L₂.map ((residue (traceTransportBall K)).comp (f₂.codRestrict (traceTransportBall K) hf₂)))
    (hT : TransportLineIntrinsic C D T)
    (arms : ∀ᶠ m : ℕ in atTop,
    ∀ n : ℕ,
    let J := (Ideal.span {(p : traceTransportBall K)})^(n+1)
    let R := traceTransportBall K ⧸ J
    let ρ := Ideal.Quotient.mk J
    let I := Ideal.span {(p:R)}
    let g := traceTransportPadicPD p R
    let W₀ := ((jetModelUniversal L₁).map (traceIntegralConstant f₁ hf₁)).map ρ
    let W := ((jetModelUniversal L₂).map (traceIntegralConstant f₂ hf₂)).map ρ
    ∀ result : Prop, (∀
   {V JW U S : Type} [CommRing V] [CommRing JW]
  [CommRing U] [CommRing S]
  [Algebra R V] [Algebra R JW]
  [Algebra R U] [Algebra R S]
  [Algebra W₀.CoordinateRing JW] [Algebra (pdInfinityRing W₀) JW] [Algebra V JW] [Algebra (pdAffineIntersection W₀) JW] [Algebra (pdInfinityRing W₀) V]
  [IsScalarTower R W₀.CoordinateRing JW] [IsScalarTower R (pdInfinityRing W₀) JW] [IsScalarTower R V JW]
  [IsScalarTower R (pdAffineIntersection W₀) JW] [IsScalarTower R (pdInfinityRing W₀) V]
  [IsScalarTower W₀.CoordinateRing (pdAffineIntersection W₀) JW] [IsScalarTower (pdInfinityRing W₀) (pdAffineIntersection W₀) JW] [IsScalarTower (pdInfinityRing W₀) V JW]
  [Algebra V S] [Algebra W₀.CoordinateRing S] [Algebra U S] [Algebra JW S] [Algebra W₀.CoordinateRing U]
  [IsScalarTower R V S] [IsScalarTower R W₀.CoordinateRing S] [IsScalarTower R U S]
  [IsScalarTower R JW S] [IsScalarTower R W₀.CoordinateRing U]
  [IsScalarTower V JW S] [IsScalarTower W₀.CoordinateRing JW S] [IsScalarTower W₀.CoordinateRing U S]
  (aW bW : (pdInfinityRing W₀)) (cW dW : W₀.CoordinateRing)
  [IsLocalization.Away aW (pdAffineIntersection W₀)] [IsLocalization.Away bW V]
  [IsLocalization.Away (aW*bW) JW] [IsLocalization.Away (algebraMap (pdInfinityRing W₀) V aW) JW]
  [IsLocalization.Away cW JW] [IsLocalization.Away dW U]
  [IsLocalization.Away (cW*dW) S] [IsLocalization.Away (algebraMap W₀.CoordinateRing U cW) S]
    (habW : IsCoprime aW bW) (hcdW : IsCoprime cW dW)
    (L : W.CoordinateRing →ₐ[R] U ⧸ I.map (algebraMap R U))
    (H : pdInfinityRing W →ₐ[R] V ⧸ I.map (algebraMap R V))
    (hcw : let x := fun v => torsorResidue22 R I U S (L v)
           let t := fun v => torsorResidue22 R I V S (H v)
           t (traceFrobT W) = x (traceFrobX W) * t (traceFrobZ W) ∧
           x (traceFrobY W) * t (traceFrobZ W) = 1),
      torsorArm23 (I:=I) (W:=W) (W₀:=W₀) aW bW cW dW L H (p^(r*m))
        (fun z => MvPolynomial.map ρ (u i z)) (fun z => MvPolynomial.map ρ (MvPolynomial.map f (v z))) (C.map ρ) (A.map ρ) (X.map ρ) →
      torsorArm23 (I:=I) (W:=W) (W₀:=W₀) aW bW cW dW L H (p^(r*m))
        (fun z => MvPolynomial.map ρ (u j z)) (fun z => MvPolynomial.map ρ (MvPolynomial.map f (v z))) (D.map ρ) (B.map ρ) (Y.map ρ) →
      result) → result) :

    traceGauge (transportShortEntry D) * Y.map (traceTransportBall K).subtype *
      traceGauge (-transportShortEntry B) * S =
    T * (traceGauge (transportShortEntry C) * X.map (traceTransportBall K).subtype *
      traceGauge (-transportShortEntry A)) := by
  have src := transportIntrinsicGrow24 hq pow₁ hx₁ hu₁ hv f₁ hf₁ inj₁ hp hπ L₁ A B hA hB hS
  have tgt := transportIntrinsicGrow24 hq pow₂ hx₂ hu₂ hv f₂ hf₂ inj₂ hp hπ L₂ C D hC hD hT
  exact torsorGrow24 (A:=A) (B:=B) (C:=C) (D:=D)
    (W:=(jetModelUniversal L₁).map (traceIntegralConstant f₁ hf₁))
    (Z:=(jetModelUniversal L₂).map (traceIntegralConstant f₂ hf₂))
    π ker card dvd hq f u v h i j hv (traceTransportBall K).subtype X Y S T
    (transportShortEntry A) (transportShortEntry B) (transportShortEntry C) (transportShortEntry D)
    (transportIntrinsicUnit24 src.1).2 (transportIntrinsicUnit24 tgt.1).2 src.2 tgt.2 arms
#print axioms transportIntrinsicArms24
end Q484.CrystalFull
