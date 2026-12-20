import Q484.CrystalFull.TransportTorsorGrow24
namespace Q484.CrystalFull
open Filter IsLocalRing Q484.Crystal
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true

def torsorArmsAt24 {R₂ : Type} [CommRing R₂] (I : Ideal R₂) (q : ℕ)
    (W₀ H Z Z' : WeierstrassCurve.Affine R₂)
    [W₀.IsElliptic] [H.IsElliptic] [Z.IsElliptic] [Z'.IsElliptic]
    (u₁ u₂ v : Fin 4 → MvPolynomial (Fin 2) R₂)
    (X Y₂ : Matrix (Fin 2) (Fin 2) R₂) : Prop :=
    let W := W₀
    ∀ result : Prop, (∀
   {V JW U S : Type} [CommRing V] [CommRing JW]
  [CommRing U] [CommRing S]
  [Algebra R₂ V] [Algebra R₂ JW]
  [Algebra R₂ U] [Algebra R₂ S]
  [Algebra W₀.CoordinateRing JW] [Algebra (pdInfinityRing W₀) JW] [Algebra V JW] [Algebra (pdAffineIntersection W₀) JW] [Algebra (pdInfinityRing W₀) V]
  [IsScalarTower R₂ W₀.CoordinateRing JW] [IsScalarTower R₂ (pdInfinityRing W₀) JW] [IsScalarTower R₂ V JW]
  [IsScalarTower R₂ (pdAffineIntersection W₀) JW] [IsScalarTower R₂ (pdInfinityRing W₀) V]
  [IsScalarTower W₀.CoordinateRing (pdAffineIntersection W₀) JW] [IsScalarTower (pdInfinityRing W₀) (pdAffineIntersection W₀) JW] [IsScalarTower (pdInfinityRing W₀) V JW]
  [Algebra V S] [Algebra W₀.CoordinateRing S] [Algebra U S] [Algebra JW S] [Algebra W₀.CoordinateRing U]
  [IsScalarTower R₂ V S] [IsScalarTower R₂ W₀.CoordinateRing S] [IsScalarTower R₂ U S]
  [IsScalarTower R₂ JW S] [IsScalarTower R₂ W₀.CoordinateRing U]
  [IsScalarTower V JW S] [IsScalarTower W₀.CoordinateRing JW S] [IsScalarTower W₀.CoordinateRing U S]
  (aW bW : (pdInfinityRing W₀)) (cW dW : W₀.CoordinateRing)
  [IsLocalization.Away aW (pdAffineIntersection W₀)] [IsLocalization.Away bW V]
  [IsLocalization.Away (aW*bW) JW] [IsLocalization.Away (algebraMap (pdInfinityRing W₀) V aW) JW]
  [IsLocalization.Away cW JW] [IsLocalization.Away dW U]
  [IsLocalization.Away (cW*dW) S] [IsLocalization.Away (algebraMap W₀.CoordinateRing U cW) S]
    (habW : IsCoprime aW bW) (hcdW : IsCoprime cW dW)
    (L : W.CoordinateRing →ₐ[R₂] U ⧸ I.map (algebraMap R₂ U))
    (HH : pdInfinityRing W →ₐ[R₂] V ⧸ I.map (algebraMap R₂ V))
    (hcw : let x := fun v₂ => torsorResidue22 R₂ I U S (L v₂)
           let t := fun v₂ => torsorResidue22 R₂ I V S (HH v₂)
           t (traceFrobT W) = x (traceFrobX W) * t (traceFrobZ W) ∧
           x (traceFrobY W) * t (traceFrobZ W) = 1),
      torsorArm23 (I:=I) (W:=W) (W₀:=W₀) aW bW cW dW L HH q
        u₁ v H H X →
      torsorArm23 (I:=I) (W:=W) (W₀:=W₀) aW bW cW dW L HH q
        u₂ v Z' Z Y₂ →
      result) → result
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [Algebra ℤ_[p] (traceTransportBall K)]
    {O₂ : Type*} [CommRing O₂] {ι₀ : Type*}
    {R₁ : Type} [CommRing R₁] [IsDomain R₁] [CharZero R₁]
    (r : ℕ) (f : O₂ →+* traceTransportBall K)
    (u : ι₀ → Fin 4 → MvPolynomial (Fin 2) (traceTransportBall K))
    (v₂ : Fin 4 → MvPolynomial (Fin 2) O₂) (ii jj : ι₀)
    (Z Z' H : WeierstrassCurve (traceTransportBall K))
    [Z.IsElliptic] [Z'.IsElliptic] [H.IsElliptic]
    (X Y₂ : Matrix (Fin 2) (Fin 2) (traceTransportBall K))
    (f₁ : R₁ →+* K) (hf₁ : ∀ x, ‖f₁ x‖ ≤ 1)
    (L₁ : WeierstrassCurve R₁) [L₁.IsElliptic]

def torsorArmsElim24 : Prop :=
    ∀ᶠ m : ℕ in atTop,
    ∀ n : ℕ,
    let J := (Ideal.span {(p : traceTransportBall K)})^(n+1)
    let R₂ := traceTransportBall K ⧸ J
    let π₂ := Ideal.Quotient.mk J
    let I := Ideal.span {(p:R₂)}
    let g := traceTransportPadicPD p R₂
    let W₀ := ((jetModelUniversal L₁).map (traceIntegralConstant f₁ hf₁)).map π₂
    let W := ((jetModelUniversal L₁).map (traceIntegralConstant f₁ hf₁)).map π₂
    torsorArmsAt24 I (p^(r*m)) W₀ (H.map π₂) (Z.map π₂) (Z'.map π₂)
      (fun z => MvPolynomial.map π₂ (u ii z)) (fun z => MvPolynomial.map π₂ (u jj z))
      (fun z => MvPolynomial.map π₂ (MvPolynomial.map f (v₂ z))) (X.map π₂) (Y₂.map π₂)

theorem torsorArmsElim24_eq :
    torsorArmsElim24 (p:=p) r f u v₂ ii jj Z Z' H X Y₂ f₁ hf₁ L₁ =
    (∀ᶠ m : ℕ in atTop,
    ∀ n : ℕ,
    let J := (Ideal.span {(p : traceTransportBall K)})^(n+1)
    let R₂ := traceTransportBall K ⧸ J
    let π₂ := Ideal.Quotient.mk J
    let I := Ideal.span {(p:R₂)}
    let g := traceTransportPadicPD p R₂
    let W₀ := ((jetModelUniversal L₁).map (traceIntegralConstant f₁ hf₁)).map π₂
    let W := ((jetModelUniversal L₁).map (traceIntegralConstant f₁ hf₁)).map π₂
    ∀ result : Prop, (∀
   {V JW U S : Type} [CommRing V] [CommRing JW]
  [CommRing U] [CommRing S]
  [Algebra R₂ V] [Algebra R₂ JW]
  [Algebra R₂ U] [Algebra R₂ S]
  [Algebra W₀.CoordinateRing JW] [Algebra (pdInfinityRing W₀) JW] [Algebra V JW] [Algebra (pdAffineIntersection W₀) JW] [Algebra (pdInfinityRing W₀) V]
  [IsScalarTower R₂ W₀.CoordinateRing JW] [IsScalarTower R₂ (pdInfinityRing W₀) JW] [IsScalarTower R₂ V JW]
  [IsScalarTower R₂ (pdAffineIntersection W₀) JW] [IsScalarTower R₂ (pdInfinityRing W₀) V]
  [IsScalarTower W₀.CoordinateRing (pdAffineIntersection W₀) JW] [IsScalarTower (pdInfinityRing W₀) (pdAffineIntersection W₀) JW] [IsScalarTower (pdInfinityRing W₀) V JW]
  [Algebra V S] [Algebra W₀.CoordinateRing S] [Algebra U S] [Algebra JW S] [Algebra W₀.CoordinateRing U]
  [IsScalarTower R₂ V S] [IsScalarTower R₂ W₀.CoordinateRing S] [IsScalarTower R₂ U S]
  [IsScalarTower R₂ JW S] [IsScalarTower R₂ W₀.CoordinateRing U]
  [IsScalarTower V JW S] [IsScalarTower W₀.CoordinateRing JW S] [IsScalarTower W₀.CoordinateRing U S]
  (aW bW : (pdInfinityRing W₀)) (cW dW : W₀.CoordinateRing)
  [IsLocalization.Away aW (pdAffineIntersection W₀)] [IsLocalization.Away bW V]
  [IsLocalization.Away (aW*bW) JW] [IsLocalization.Away (algebraMap (pdInfinityRing W₀) V aW) JW]
  [IsLocalization.Away cW JW] [IsLocalization.Away dW U]
  [IsLocalization.Away (cW*dW) S] [IsLocalization.Away (algebraMap W₀.CoordinateRing U cW) S]
    (habW : IsCoprime aW bW) (hcdW : IsCoprime cW dW)
    (L : W.CoordinateRing →ₐ[R₂] U ⧸ I.map (algebraMap R₂ U))
    (HH : pdInfinityRing W →ₐ[R₂] V ⧸ I.map (algebraMap R₂ V))
    (hcw : let x := fun v₂ => torsorResidue22 R₂ I U S (L v₂)
           let t := fun v₂ => torsorResidue22 R₂ I V S (HH v₂)
           t (traceFrobT W) = x (traceFrobX W) * t (traceFrobZ W) ∧
           x (traceFrobY W) * t (traceFrobZ W) = 1),
      torsorArm23 (I:=I) (W:=W) (W₀:=W₀) aW bW cW dW L HH (p^(r*m))
        (fun z => MvPolynomial.map π₂ (u ii z)) (fun z => MvPolynomial.map π₂ (MvPolynomial.map f (v₂ z))) (H.map π₂) (H.map π₂) (X.map π₂) →
      torsorArm23 (I:=I) (W:=W) (W₀:=W₀) aW bW cW dW L HH (p^(r*m))
        (fun z => MvPolynomial.map π₂ (u jj z)) (fun z => MvPolynomial.map π₂ (MvPolynomial.map f (v₂ z))) (Z'.map π₂) (Z.map π₂) (Y₂.map π₂) →
      result) → result) := rfl
#print axioms torsorArmsElim24_eq
end Q484.CrystalFull

