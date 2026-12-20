import Q484.Crystal.ExceptionDeuringLiftN6
import Q484.CrystalFull.TransportIntrinsicArms24
namespace Q484.Crystal.NeroFirstCopy
open Filter IsLocalRing Q484.CrystalFull WeierstrassCurve Q484.JointCrystal
set_option maxHeartbeats 18000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem firstDeuringArmsN6
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F]
    (ι : F →+* K) [DecidableEq (ResidueField (transportIntegralPlace ι))] :
    let O := transportIntegralPlace ι
    let α := transportIntegralEmbedding ι
    ∀ (deuring : ∀ (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic]
      (a : AddMonoid.End Y.toAffine.Point), TraceRationalMap a → a ≠ 0 →
        entry75DeuringScheme F p Y a)
    (Y : WeierstrassCurve (ResidueField O)) [Y.IsElliptic]
    {S : Type} [Ring S] (ιS : S →+* AddMonoid.End Y.toAffine.Point)
    (inj : Function.Injective ιS) (ρ : S →+* M₂) (d j : S) (w a : K)
    (hw : w ≠ 0) (ha : a ≠ 0)
    (hD : ρ d = !![w,0;0,-w]) (hJ : ρ j = !![0,a^2;-(a^2)⁻¹,0])
    (R : WeierstrassCurve (traceTransportBall K)) [R.IsElliptic]
    (hr : R.map (residue _) = Y.map (ResidueField.map α)),
    let β := fun i => firstQuotientArrow d j (firstThreeAddress i)
    (∀ i, TraceRationalMap (ιS (β i))) →
    (∀ i, TransportIntegralAction O ι α Y (ιS (β i)) R (ρ (β i))) →
    (∀ (U : M₂), U⁻¹ * 1 = ρ (firstQuotientArrow d j 1) * U⁻¹) ∧
    ∃ L : IntermediateField ℚ F, FiniteDimensional ℚ L ∧
    ∃ M : IntermediateField ℚ F, FiniteDimensional ℚ M ∧ L ≤ M ∧
    ∃ (V : Fin 3 → WeierstrassCurve (integralPart O.toSubring L))
      (v : Fin 3 → VariableChange (integralPart O.toSubring L))
      (Q D : Fin 3 → (Matrix (Fin 2) (Fin 2) M)ˣ) (C : Fin 3 → M₂),
      ∀ i, TransportIntegralLine O L M Y (ιS (β i)) (V i) (v i) (Q i) (D i) ∧
        let t := (integralPart O.toSubring L).subtype
        let H := ((v i).map t • (V i).map t).map α
        let X₀ := ((D i * Q i * (D i)⁻¹).val.map M.val).map ι
        TransportLineIntrinsic R H (C i) ∧ (C i).det = 1 ∧ X₀ * C i = C i * ρ (β i) ∧
        ∀ (Z Z' : WeierstrassCurve (traceTransportBall K)) [Z.IsElliptic] [Z'.IsElliptic],
        Z.map (residue _) = Y.map (ResidueField.map α) →
        Z'.map (residue _) = Y.map (ResidueField.map α) →
        ∃ S₁ T₁ : M₂, TransportLineIntrinsic H Z S₁ ∧ TransportLineIntrinsic H Z' T₁ ∧
          S₁.det = 1 ∧ T₁.det = 1 ∧ ∀ U U' : M₂,
          TransportLineIntrinsic R Z U → TransportLineIntrinsic R Z' U' →
          U.det = 1 → U'.det = 1 →
          ∀ {r deg : ℕ} [Algebra ℤ_[p] (traceTransportBall K)]
    {O₂ k : Type*} [CommRing O₂] [Field k] [Finite k]
    {ι₀ : Type*} [Finite ι₀] (π : O₂ →+* k)
    (ker : RingHom.ker π = Ideal.span {(p:O₂)}) (card : Nat.card k = p^deg)
    (dvd : deg ∣ r) (hq : 1 < p^r) (f : O₂ →+* traceTransportBall K)
    (u : ι₀ → Fin 4 → MvPolynomial (Fin 2) (traceTransportBall K))
    (v₂ : Fin 4 → MvPolynomial (Fin 2) O₂)
    (h : ∀ a ii, MvPolynomial.map (residue (traceTransportBall K)) (u a ii) =
      MvPolynomial.map (residue (traceTransportBall K)) (MvPolynomial.map f (v₂ ii))) 
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]

    (ii jj : ι₀) (hv : ¬ IsUnit (p:traceTransportBall K))
    (hp : 1 < (p:ℝ)) (hπ : ‖(p:K)‖ = 1/(p:ℝ))
    (X Y₂ : Matrix (Fin 2) (Fin 2) (traceTransportBall K))
    {R₁ : Type} [CommRing R₁] [IsDomain R₁] [CharZero R₁] [Algebra ℤ_[p] R₁]
    [IsAdicComplete (Ideal.span {(p:R₁)}) R₁]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries (Fin 5) R₁)}) (MvPowerSeries (Fin 5) R₁)]
    (pow₁ : ∀ x : R₁, x^(p^r)-x ∈ Ideal.span {(p:R₁)})
    (hx₁ : ¬ IsUnit (p:R₁)) (hu₁ : ¬ IsUnit (p:MvPowerSeries (Fin 5) R₁))
    (f₁ : R₁ →+* K) (hf₁ : ∀ x, ‖f₁ x‖ ≤ 1) (inj₁ : Function.Injective f₁)
    (L₁ : WeierstrassCurve R₁) [L₁.IsElliptic]
    (hB : R.map (residue _) = L₁.map ((residue (traceTransportBall K)).comp (f₁.codRestrict (traceTransportBall K) hf₁)))
    (arms : ∀ᶠ m : ℕ in atTop,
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
      result) → result),
    traceGauge (transportShortEntry H) * X.map (traceTransportBall K).subtype *
      traceGauge (-transportShortEntry H) = X₀ →
    U'⁻¹ * (traceGauge (transportShortEntry Z') * Y₂.map (traceTransportBall K).subtype *
      traceGauge (-transportShortEntry Z)) = ρ (β i) * U⁻¹ := by
  intro O α deuring Y _ S _ ιS inj ρ d j w a hw ha hD hJ R _ hr β rat act
  obtain ⟨hid,L,hL,M,hM,le,V,v,Q,D,C,lines⟩ :=
    firstDeuringLiftN6 (p:=p) ι deuring Y ιS inj ρ d j w a hw ha hD hJ R hr rat act
  refine ⟨hid,L,hL,M,hM,le,V,v,Q,D,C,?_⟩
  intro i
  obtain ⟨left,hc,dc,eq,go⟩ := lines i
  refine ⟨left,hc,dc,eq,?_⟩
  intro Z Z' _ _ hz hz'
  obtain ⟨S₁,T₁,hs,ht,ds,dt,ready⟩ := go Z Z' hz hz'
  refine ⟨S₁,T₁,hs,ht,ds,dt,?_⟩
  intro U U' src dst du du' r deg _ O₂ k _ _ _ ι₀ _ π ker card dvd hq f u v₂ h _
    ii jj hv hp hπ X Y₂ R₁ _ _ _ _ _ _ pow₁ hx₁ hu₁ f₁ hf₁ inj₁ L₁ _ hB arms readX
  let t := (integralPart O.toSubring L).subtype
  let H := ((v i).map t • (V i).map t).map α
  letI : H.IsElliptic := (left.reduction α).2.1
  have hh : H.map (residue _) = Y.map (ResidueField.map α) := (left.reduction α).1
  apply ready U U' _ src dst du du'
  have sel := transportIntrinsicArms24 (A:=H) (B:=Z) (C:=H) (D:=Z') π ker card dvd hq
    f u v₂ h ii jj hv hp hπ X Y₂ S₁ T₁ pow₁ hx₁ hu₁ f₁ hf₁ inj₁ L₁
    (hh.trans (hr.symm.trans hB)) (hz.trans (hr.symm.trans hB)) hs
    pow₁ hx₁ hu₁ f₁ hf₁ inj₁ L₁ (hh.trans (hr.symm.trans hB)) (hz'.trans (hr.symm.trans hB)) ht arms
  rw [readX] at sel
  exact sel

#print axioms firstDeuringArmsN6
end Q484.Crystal.NeroFirstCopy
