import Q484.CrystalFull.TransportTorsorSelected23
import Q484.CrystalFull.TransportShortPairGrowN6
namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial Filter IsLocalRing
universe u
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency true
theorem torsorGrow24 {p r deg : ℕ} [Fact p.Prime]
    {K : Type u} [NormedField K] [IsUltrametricDist K] [CharZero K] [Algebra ℤ_[p] (traceTransportBall K)]
    {O k : Type*} [CommRing O] [Field k] [Finite k]
    {ι₀ : Type*} [Finite ι₀] (π : O →+* k)
    (ker : RingHom.ker π = Ideal.span {(p:O)}) (card : Nat.card k = p^deg)
    (dvd : deg ∣ r) (hq : 1 < p^r) (f : O →+* traceTransportBall K)
    (u : ι₀ → Fin 4 → MvPolynomial (Fin 2) (traceTransportBall K))
    (v : Fin 4 → MvPolynomial (Fin 2) O)
    (h : ∀ a i, MvPolynomial.map (residue (traceTransportBall K)) (u a i) =
      MvPolynomial.map (residue (traceTransportBall K)) (MvPolynomial.map f (v i))) 
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
    {F : Type*} [Field F]
    {A B C D W Z : WeierstrassCurve.Affine (traceTransportBall K)}
    [A.IsElliptic] [B.IsElliptic] [C.IsElliptic] [D.IsElliptic] [W.IsElliptic] [Z.IsElliptic]
    (i j : ι₀)
    (hv : ¬ IsUnit (p:(traceTransportBall K))) (ι : (traceTransportBall K) →+* F)
    (X Y : Matrix (Fin 2) (Fin 2) (traceTransportBall K)) (S T : Matrix (Fin 2) (Fin 2) F)
    (a b c d : F) (hs : IsUnit S) (ht : IsUnit T)
    (src : ShortGrowEventN6 hv ι A B W a b S r)
    (tgt : ShortGrowEventN6 hv ι C D Z c d T r)
    (arms : ∀ᶠ m : ℕ in atTop,
    ∀ n : ℕ,
    let J := (Ideal.span {(p : traceTransportBall K)})^(n+1)
    let R := traceTransportBall K ⧸ J
    let ρ := Ideal.Quotient.mk J
    let I := Ideal.span {(p:R)}
    let g := traceTransportPadicPD p R
    let W₀ := W.map ρ
    let W := Z.map ρ
    ∀ result : Prop, (∀
   {V JW U S : Type u} [CommRing V] [CommRing JW]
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
    traceGauge d * Y.map ι * traceGauge (-b) * S = T * (traceGauge c * X.map ι * traceGauge (-a)) := by
  apply torsorSelected23 (A:=A) (B:=B) (C:=C) (D:=D) (W:=W) (Z:=Z)
    π ker card dvd hq f u v h i j hv ι X Y S T a b c d hs ht
  filter_upwards [transport_short_pair_growN6 src tgt,arms] with m e both
  obtain ⟨l,j₀,k,t,hl,hk,el,ek⟩ := e
  exact ⟨l,j₀,k,t,hl,hk,el,ek,both⟩
#print axioms torsorGrow24
end Q484.CrystalFull
