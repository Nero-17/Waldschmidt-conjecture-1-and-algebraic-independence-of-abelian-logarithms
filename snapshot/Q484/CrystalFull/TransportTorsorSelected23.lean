import Q484.CrystalFull.TransportTorsorPair23
import Q484.CrystalFull.TransportArrowSelectedEvent23
namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial Filter IsLocalRing
universe u
set_option maxHeartbeats 12000000
set_option backward.isDefEq.respectTransparency true
theorem torsorSelected23 {p r deg : ℕ} [Fact p.Prime]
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
    (event : ∀ᶠ m : ℕ in atTop, ∃ (l : TraceFrobRelated p (r*m) A W) (j₀ : TraceFrobRelated p (r*m) B W)
    (k : TraceFrobRelated p (r*m) C Z) (t : TraceFrobRelated p (r*m) D Z),
    (IsUnit ((l.matrix hv).map ι)) ∧ (IsUnit ((k.matrix hv).map ι)) ∧
    ((l.matrix hv).map ι * traceGauge (-a) * S⁻¹ = (j₀.matrix hv).map ι * traceGauge (-b)) ∧
    ((k.matrix hv).map ι * traceGauge (-c) * T⁻¹ = (t.matrix hv).map ι * traceGauge (-d)) ∧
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
  apply transport_arrow_selected_event23 (A:=A) (B:=B) (C:=C) (D:=D) (W:=W) (Z:=Z) (r:=r) hv ι X Y S T a b c d hs ht
  filter_upwards [event,torsorPair23 π ker card dvd hq f u v h] with m ev pair
  obtain ⟨l,j₀,k,t,hl,hk,el,ek,data⟩ := ev
  refine ⟨l,j₀,k,t,hl,hk,el,ek,?_⟩
  intro n ρ g P Q U₁ V₁
  apply data n
  intro V JW U S _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  intro aW bW cW dW _ _ _ _ _ _ _ _ habW hcdW L H hcw
  intro left right
  exact pair n (W:=Z.map ρ) (W₀:=W.map ρ) (JW:=JW) (S:=S) aW bW cW dW habW hcdW L H hcw
    i j (C.map ρ) (A.map ρ) (D.map ρ) (B.map ρ) U₁ P V₁ Q (X.map ρ) (Y.map ρ) left right
#print axioms torsorSelected23
end Q484.CrystalFull
