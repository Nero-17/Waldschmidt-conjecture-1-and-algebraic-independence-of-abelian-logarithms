import Q484.CrystalFull.TransportLiftShiftPair
import Q484.CrystalFull.TransportUnramifiedClose
namespace Q484.Crystal
open MvPowerSeries Filter IsLocalRing Q484.CrystalFull
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 18000000

set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
def TransportShiftConclusion
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F)
    (ι : F →+* K) (α : O →+* traceTransportBall K) [IsLocalHom α]
    (T T' : WeierstrassCurve O) [T.IsElliptic] [T'.IsElliptic]
    (D₂ : WeierstrassCurve (ResidueField O)) [D₂.IsElliptic]
    (P₀ P₀' : Matrix (Fin 2) (Fin 2) F)
    (Z₀ Z₀' : WeierstrassCurve F) [Z₀.IsElliptic] [Z₀'.IsElliptic]
    (extra : Finset O) (extra₂ : Finset (ResidueField O)) : Prop :=
    letI := transport_ball_algebra p K
      ∃ k₀ : Subfield (ResidueField (traceTransportBall K)), Finite k₀ ∧
        Function.Surjective (transportPreimageMap ((ResidueField.map α).comp (residue O)) k₀) ∧
        (∀ z ∈ extra₂, ResidueField.map α z ∈ k₀) ∧
        (∀ l, ResidueField.map α (jetModelCoeffs D₂ l) ∈ k₀) ∧
        let S := transportPreimage ((ResidueField.map α).comp (residue O)) k₀
        (∀ z ∈ extra, z ∈ S) ∧
          letI : Algebra S F := ((algebraMap O F).comp S.subtype).toAlgebra
          let δ := α.comp S.subtype
          ∃ (X X' : WeierstrassCurve.Affine S) (good : X.IsElliptic) (good' : X'.IsElliptic),
          letI := good
          letI := good'
          X.map S.subtype = T ∧ X'.map S.subtype = T' ∧
          let D₁ : WeierstrassCurve F := X.map (algebraMap S F)
          let D₁' : WeierstrassCurve F := X'.map (algebraMap S F)
          ∃ (hX : Z₀ = D₁) (hX' : Z₀' = D₁'),
          let ρ := transportPreimageMap ((ResidueField.map α).comp (residue O)) k₀
          X'.map ρ = X.map ρ ∧
          ∃ R : Subalgebra ℤ_[p] (traceTransportBall K), Module.Finite ℤ_[p] R ∧
          Module.Free ℤ_[p] R ∧
          ∃ compR : IsAdicComplete (Ideal.span {(p:R)}) R,
          letI := compR
          ∃ γ : R →+* k₀, Function.Surjective γ ∧ RingHom.ker γ = Ideal.span {(p:R)} ∧
          (∀ z, k₀.subtype (γ z) = residue (traceTransportBall K) z.val) ∧
          ∃ (J₀ : WeierstrassCurve R) (goodJ : J₀.IsElliptic),
          letI := goodJ
          J₀.map γ = X.map ρ ∧
          ∃ r : ℕ, Nat.card k₀ = p^r ∧ 1 < p^r ∧
          (∀ x : R, x^(p^r)-x ∈ Ideal.span {(p:R)}) ∧ ¬ IsUnit (p:R) ∧
          ∃ compM : IsAdicComplete (Ideal.span {(p:MvPowerSeries (Fin 5) R)}) (MvPowerSeries (Fin 5) R),
          letI := compM
          ∃ (hu : ¬ IsUnit (p:MvPowerSeries (Fin 5) R)) (hv : ¬ IsUnit (p:traceTransportBall K)),
          let f := (traceTransportBall K).subtype.comp R.val.toRingHom
          ∃ hf : ∀ x, ‖f x‖ ≤ 1, Function.Injective f ∧
          D₂.map (ResidueField.map α) = J₀.map ((residue (traceTransportBall K)).comp (f.codRestrict (traceTransportBall K) hf)) ∧
    let A := jetModelUniversal J₀
    let W := A.map (traceIntegralConstant f hf)
    let E := fun t : {x : (Fin 5) → K // ∀ i, ‖x i‖ < 1} => A.map (traceIntegralEval f hf t.val t.property)
    let M := fun i : (Fin 5) => (traceCompleteConnection A hu
      ((pderiv i : Derivation R (MvPowerSeries (Fin 5) R) (MvPowerSeries (Fin 5) R)).restrictScalars ℤ_[p])).map
        (MvPowerSeries.map f)
    ∃ P B : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K),
      P.map constantCoeff = 1 ∧ B.map constantCoeff = 1 ∧ P * B = 1 ∧ B * P = 1 ∧
      (∀ i, P.map (pderiv i) = M i * P) ∧ (∀ i, B.map (pderiv i) = -(B * M i)) ∧
      (∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 (((p^r:ℕ) : ℝ) * d.degree) ∧
        ‖coeff d (B i j)‖ ≤ max 1 (((p^r:ℕ) : ℝ) * d.degree)) ∧
      ∃ k : TraceFrobRelated p r W W, ∃ U : Matrix (Fin 2) (Fin 2) K,
      U * (k.matrix hv).map (traceTransportBall K).subtype = 1 ∧
      (k.matrix hv).map (traceTransportBall K).subtype * U = 1 ∧
      ∃ s t : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1},
        T.map α = E s ∧ T'.map α = E t ∧ X.map δ = E s ∧ X'.map δ = E t ∧
        (∀ k, s.val k = (traceTransportBall K).subtype (jetModelCoeffs (T.map α) k) -
          f (jetModelCoeffs J₀ k)) ∧
        (∀ k, t.val k = (traceTransportBall K).subtype (jetModelCoeffs (T'.map α) k) -
          f (jetModelCoeffs J₀ k)) ∧
      let L := traceGauge (transportShortEntry (E t)) * P.map (traceTransportValue t.val) *
        B.map (traceTransportValue s.val) * traceGauge (-transportShortEntry (E s))
      let C := traceGauge (transportShortEntry (E s)) * P.map (traceTransportValue s.val) *
        B.map (traceTransportValue t.val) * traceGauge (-transportShortEntry (E t))
      L * C = 1 ∧ C * L = 1 ∧ C = L⁻¹ ∧ C.det = 1 ∧
      C⁻¹ * P₀.map ι * C = P₀'.map ι

def TransportShiftDescent
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F)
    (ι : F →+* K) (α : O →+* traceTransportBall K) [IsLocalHom α]
    (T T' : WeierstrassCurve O) [T.IsElliptic] [T'.IsElliptic]
    (D₂ : WeierstrassCurve (ResidueField O)) [D₂.IsElliptic]
    (P₀ P₀' : Matrix (Fin 2) (Fin 2) F)
    {Z₀ Z₀' : WeierstrassCurve F} [Z₀.IsElliptic] [Z₀'.IsElliptic]
    (u : Z₀.toAffine.FunctionField →ₐ[F] Z₀.toAffine.FunctionField)
    (u' : Z₀'.toAffine.FunctionField →ₐ[F] Z₀'.toAffine.FunctionField)
    {M M₂ : Type} [Field M] [Field M₂] [Algebra (↥O) M] [Algebra (↥O) M₂]
    (x y : M) (x₂ y₂ : M₂) (P₁ q : M) (p₂ q₂ : M₂)
    {K₃ : Type} [Field K₃] [Algebra (ResidueField O) K₃] (x₃ y₃ : K₃)
    (extra : Finset O) (extra₂ : Finset (ResidueField O))
    (f : Algebra.adjoin (↥O) ({x,y} : Set M) →+* Algebra.adjoin (ResidueField O) ({x₃,y₃} : Set K₃))
    (g : Algebra.adjoin (↥O) ({x/y,y⁻¹} : Set M) →+* Algebra.adjoin (ResidueField O) ({x₃/y₃,y₃⁻¹} : Set K₃))
    (f₂ : Algebra.adjoin (↥O) ({x₂,y₂} : Set M₂) →+* Algebra.adjoin (ResidueField O) ({x₃,y₃} : Set K₃))
    (g₂ : Algebra.adjoin (↥O) ({x₂/y₂,y₂⁻¹} : Set M₂) →+* Algebra.adjoin (ResidueField O) ({x₃/y₃,y₃⁻¹} : Set K₃)) : Prop :=
    letI := transport_ball_algebra p K
    let R := Algebra.adjoin (↥O) ({x,y} : Set M)
    let S := Algebra.adjoin (↥O) ({x/y,y⁻¹} : Set M)
    let R₂ := Algebra.adjoin (↥O) ({x₂,y₂} : Set M₂)
    let S₂ := Algebra.adjoin (↥O) ({x₂/y₂,y₂⁻¹} : Set M₂)
    ∀ (d : R) (d₂ : R₂) (b : S) (b₂ : S₂) (e : R) (e₂ : R₂) (m : ℕ),
      f d = f₂ d₂ → f d ≠ 0 → g b = g₂ b₂ → f e = f₂ e₂ →
      ∀ k₀ : Subfield (ResidueField (traceTransportBall K)), Finite k₀ →
        Function.Surjective (transportPreimageMap ((ResidueField.map α).comp (residue O)) k₀) →
        (∀ z ∈ extra₂, ResidueField.map α z ∈ k₀) →
        (∀ l, ResidueField.map α (jetModelCoeffs D₂ l) ∈ k₀) →
        let S := transportPreimage ((ResidueField.map α).comp (residue O)) k₀
        (∀ z ∈ extra, z ∈ S) →
        TransportReferenceIntegral S x y P₁ q d.val e.val b.val m →
        TransportReferenceIntegral S x₂ y₂ p₂ q₂ d₂.val e₂.val b₂.val m →
          letI : Algebra S F := ((algebraMap O F).comp S.subtype).toAlgebra
          let δ := α.comp S.subtype
          ∀ (X X' : WeierstrassCurve.Affine S) (good : X.IsElliptic) (good' : X'.IsElliptic),
          letI := good
          letI := good'
          X.map S.subtype = T → X'.map S.subtype = T' →
          let D₁ : WeierstrassCurve F := X.map (algebraMap S F)
          let D₁' : WeierstrassCurve F := X'.map (algebraMap S F)
          ∀ (hX : Z₀ = D₁) (hX' : Z₀' = D₁'),
          let u₁ := transportPullCast hX u
          let u₁' := transportPullCast hX' u'
          let ρ := transportPreimageMap ((ResidueField.map α).comp (residue O)) k₀
          X'.map ρ = X.map ρ →
          ∀ R : Subalgebra ℤ_[p] (traceTransportBall K), Module.Finite ℤ_[p] R →
          Module.Free ℤ_[p] R →
          ∀ compR : IsAdicComplete (Ideal.span {(p:R)}) R,
          letI := compR
          ∀ γ : R →+* k₀, Function.Surjective γ → RingHom.ker γ = Ideal.span {(p:R)} →
          (∀ z, k₀.subtype (γ z) = residue (traceTransportBall K) z.val) →
          ∀ (J₀ : WeierstrassCurve R) (goodJ : J₀.IsElliptic),
          letI := goodJ
          J₀.map γ = X.map ρ →
          ∀ r : ℕ, Nat.card k₀ = p^r → 1 < p^r →
          let f₀ := (traceTransportBall K).subtype.comp R.val.toRingHom
          ∀ (hf : ∀ x, ‖f₀ x‖ ≤ 1) (P : Prop),
          let W := (jetModelUniversal J₀).map (traceIntegralConstant f₀ hf)
          (∀ (Z : ∀ n : ℕ,
          let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
          {X : Matrix (Fin 2) (Fin 2) (traceTransportBall K ⧸ J) //
            TransportReferenceValue (traceTransportPadicPD p _) p (n+1)
              (W.map (Ideal.Quotient.mk J)) X}),
        ∀    {VT ST UT ZT : Type} [CommRing VT] [CommRing ST]
      [CommRing UT] [CommRing ZT]
      [Algebra (↥S) VT] [Algebra (↥S) ST]
      [Algebra (↥S) UT] [Algebra (↥S) ZT]
      [Algebra X.CoordinateRing ST] [Algebra (pdInfinityRing X) ST] [Algebra VT ST] [Algebra (pdAffineIntersection X) ST] [Algebra (pdInfinityRing X) VT]
      [IsScalarTower (↥S) X.CoordinateRing ST] [IsScalarTower (↥S) (pdInfinityRing X) ST] [IsScalarTower (↥S) VT ST]
      [IsScalarTower (↥S) (pdAffineIntersection X) ST] [IsScalarTower (↥S) (pdInfinityRing X) VT]
      [IsScalarTower X.CoordinateRing (pdAffineIntersection X) ST] [IsScalarTower (pdInfinityRing X) (pdAffineIntersection X) ST] [IsScalarTower (pdInfinityRing X) VT ST]
      [Algebra VT ZT] [Algebra X.CoordinateRing ZT] [Algebra UT ZT] [Algebra ST ZT] [Algebra X.CoordinateRing UT]
      [IsScalarTower (↥S) VT ZT] [IsScalarTower (↥S) X.CoordinateRing ZT] [IsScalarTower (↥S) UT ZT]
      [IsScalarTower (↥S) ST ZT] [IsScalarTower (↥S) X.CoordinateRing UT]
      [IsScalarTower VT ST ZT] [IsScalarTower X.CoordinateRing ST ZT] [IsScalarTower X.CoordinateRing UT ZT]
  (aT bT : (pdInfinityRing X)) (cT dT : X.CoordinateRing)
      [IsLocalization.Away aT (pdAffineIntersection X)] [IsLocalization.Away bT VT]
      [IsLocalization.Away (aT*bT) ST] [IsLocalization.Away (algebraMap (pdInfinityRing X) VT aT) ST]
      [IsLocalization.Away cT ST] [IsLocalization.Away dT UT]
      [IsLocalization.Away (cT*dT) ZT] [IsLocalization.Away (algebraMap X.CoordinateRing UT cT) ZT]
    (habT : IsCoprime aT bT) (hcdT : IsCoprime cT dT)
    (fT : X.CoordinateRing →ₐ[(↥S)] UT) (gT : (pdInfinityRing X) →ₐ[(↥S)] VT) (hT : (pdAffineIntersection X) →ₐ[(↥S)] ZT)
    (hfT : ∀ x, hT (algebraMap X.CoordinateRing (pdAffineIntersection X) x) = algebraMap UT ZT (fT x))
    (hgT : ∀ y, hT (algebraMap (pdInfinityRing X) (pdAffineIntersection X) y) = algebraMap VT ZT (gT y))
          (j : UT →ₐ[(↥S)] D₁.toAffine.FunctionField),
          (∀ x, j (fT x) = u₁ (algebraMap D₁.toAffine.CoordinateRing D₁.toAffine.FunctionField ((traceCurveExtension X F).affine x))) →
          (∀ x, j (algebraMap X.CoordinateRing UT x) = algebraMap D₁.toAffine.CoordinateRing D₁.toAffine.FunctionField ((traceCurveExtension X F).affine x)) →
          let X₀ := transportLiftMatrix (traceTransportBasis X).equiv (traceTransportBasis X).equiv
            (transportDoublePull (↥S) X.CoordinateRing (pdInfinityRing X) (pdAffineIntersection X)
              VT ST UT ZT aT bT cT dT habT hcdT fT gT hT hfT hgT)
          (∀ᶠ m : ℕ in atTop, (∀ n : ℕ,
            let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
            let π := Ideal.Quotient.mk J
            letI : Algebra (↥S) (traceTransportBall K ⧸ J) := (π.comp δ).toAlgebra
            TransportDoubleSource (traceTransportPadicPD p _) (n+1)
              (X.map (algebraMap (↥S) (traceTransportBall K ⧸ J))) (W.map π) p (r*m)
              (X₀.map (algebraMap (↥S) (traceTransportBall K ⧸ J))) (Z n).val)) →
        ∀    {VT' ST' UT' ZT' : Type} [CommRing VT'] [CommRing ST']
      [CommRing UT'] [CommRing ZT']
      [Algebra (↥S) VT'] [Algebra (↥S) ST']
      [Algebra (↥S) UT'] [Algebra (↥S) ZT']
      [Algebra X'.CoordinateRing ST'] [Algebra (pdInfinityRing X') ST'] [Algebra VT' ST'] [Algebra (pdAffineIntersection X') ST'] [Algebra (pdInfinityRing X') VT']
      [IsScalarTower (↥S) X'.CoordinateRing ST'] [IsScalarTower (↥S) (pdInfinityRing X') ST'] [IsScalarTower (↥S) VT' ST']
      [IsScalarTower (↥S) (pdAffineIntersection X') ST'] [IsScalarTower (↥S) (pdInfinityRing X') VT']
      [IsScalarTower X'.CoordinateRing (pdAffineIntersection X') ST'] [IsScalarTower (pdInfinityRing X') (pdAffineIntersection X') ST'] [IsScalarTower (pdInfinityRing X') VT' ST']
      [Algebra VT' ZT'] [Algebra X'.CoordinateRing ZT'] [Algebra UT' ZT'] [Algebra ST' ZT'] [Algebra X'.CoordinateRing UT']
      [IsScalarTower (↥S) VT' ZT'] [IsScalarTower (↥S) X'.CoordinateRing ZT'] [IsScalarTower (↥S) UT' ZT']
      [IsScalarTower (↥S) ST' ZT'] [IsScalarTower (↥S) X'.CoordinateRing UT']
      [IsScalarTower VT' ST' ZT'] [IsScalarTower X'.CoordinateRing ST' ZT'] [IsScalarTower X'.CoordinateRing UT' ZT']
  (aT' bT' : (pdInfinityRing X')) (cT' dT' : X'.CoordinateRing)
      [IsLocalization.Away aT' (pdAffineIntersection X')] [IsLocalization.Away bT' VT']
      [IsLocalization.Away (aT'*bT') ST'] [IsLocalization.Away (algebraMap (pdInfinityRing X') VT' aT') ST']
      [IsLocalization.Away cT' ST'] [IsLocalization.Away dT' UT']
      [IsLocalization.Away (cT'*dT') ZT'] [IsLocalization.Away (algebraMap X'.CoordinateRing UT' cT') ZT']
    (habT' : IsCoprime aT' bT') (hcdT' : IsCoprime cT' dT')
    (fT' : X'.CoordinateRing →ₐ[(↥S)] UT') (gT' : (pdInfinityRing X') →ₐ[(↥S)] VT') (hT' : (pdAffineIntersection X') →ₐ[(↥S)] ZT')
    (hfT' : ∀ x, hT' (algebraMap X'.CoordinateRing (pdAffineIntersection X') x) = algebraMap UT' ZT' (fT' x))
    (hgT' : ∀ y, hT' (algebraMap (pdInfinityRing X') (pdAffineIntersection X') y) = algebraMap VT' ZT' (gT' y))
          (j' : UT' →ₐ[(↥S)] D₁'.toAffine.FunctionField),
          (∀ x, j' (fT' x) = u₁' (algebraMap D₁'.toAffine.CoordinateRing D₁'.toAffine.FunctionField ((traceCurveExtension X' F).affine x))) →
          (∀ x, j' (algebraMap X'.CoordinateRing UT' x) = algebraMap D₁'.toAffine.CoordinateRing D₁'.toAffine.FunctionField ((traceCurveExtension X' F).affine x)) →
          let X₀' := transportLiftMatrix (traceTransportBasis X').equiv (traceTransportBasis X').equiv
            (transportDoublePull (↥S) X'.CoordinateRing (pdInfinityRing X') (pdAffineIntersection X')
              VT' ST' UT' ZT' aT' bT' cT' dT' habT' hcdT' fT' gT' hT' hfT' hgT')
          (∀ᶠ m : ℕ in atTop, (∀ n : ℕ,
            let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
            let π := Ideal.Quotient.mk J
            letI : Algebra (↥S) (traceTransportBall K ⧸ J) := (π.comp δ).toAlgebra
            TransportDoubleSource (traceTransportPadicPD p _) (n+1)
              (X'.map (algebraMap (↥S) (traceTransportBall K ⧸ J))) (W.map π) p (r*m)
              (X₀'.map (algebraMap (↥S) (traceTransportBall K ⧸ J))) (Z n).val)) →
          P) → P

theorem transport_shift_conclude
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F)
    (ι : F →+* K) (α : O →+* traceTransportBall K) [IsLocalHom α]
    (T T' : WeierstrassCurve O) [T.IsElliptic] [T'.IsElliptic]
    (D₂ : WeierstrassCurve (ResidueField O)) [D₂.IsElliptic]
    (P₀ P₀' : Matrix (Fin 2) (Fin 2) F)
    {Z₀ Z₀' : WeierstrassCurve F} [Z₀.IsElliptic] [Z₀'.IsElliptic]
    (u : Z₀.toAffine.FunctionField →ₐ[F] Z₀.toAffine.FunctionField)
    (u' : Z₀'.toAffine.FunctionField →ₐ[F] Z₀'.toAffine.FunctionField)
    {M M₂ : Type} [Field M] [Field M₂] [Algebra (↥O) M] [Algebra (↥O) M₂]
    (x y : M) (x₂ y₂ : M₂) (P₁ q : M) (p₂ q₂ : M₂)
    {K₃ : Type} [Field K₃] [Algebra (ResidueField O) K₃] (x₃ y₃ : K₃)
    (extra : Finset O) (extra₂ : Finset (ResidueField O))
    (f : Algebra.adjoin (↥O) ({x,y} : Set M) →+* Algebra.adjoin (ResidueField O) ({x₃,y₃} : Set K₃))
    (g : Algebra.adjoin (↥O) ({x/y,y⁻¹} : Set M) →+* Algebra.adjoin (ResidueField O) ({x₃/y₃,y₃⁻¹} : Set K₃))
    (f₂ : Algebra.adjoin (↥O) ({x₂,y₂} : Set M₂) →+* Algebra.adjoin (ResidueField O) ({x₃,y₃} : Set K₃))
    (g₂ : Algebra.adjoin (↥O) ({x₂/y₂,y₂⁻¹} : Set M₂) →+* Algebra.adjoin (ResidueField O) ({x₃/y₃,y₃⁻¹} : Set K₃)) (h :
    letI := transport_ball_algebra p K
    let R := Algebra.adjoin (↥O) ({x,y} : Set M)
    let S := Algebra.adjoin (↥O) ({x/y,y⁻¹} : Set M)
    let R₂ := Algebra.adjoin (↥O) ({x₂,y₂} : Set M₂)
    let S₂ := Algebra.adjoin (↥O) ({x₂/y₂,y₂⁻¹} : Set M₂)
    ∃ (d : R) (d₂ : R₂) (b : S) (b₂ : S₂) (e : R) (e₂ : R₂) (m : ℕ),
      f d = f₂ d₂ ∧ f d ≠ 0 ∧ g b = g₂ b₂ ∧ f e = f₂ e₂ ∧
      ∃ k₀ : Subfield (ResidueField (traceTransportBall K)), Finite k₀ ∧
        Function.Surjective (transportPreimageMap ((ResidueField.map α).comp (residue O)) k₀) ∧
        (∀ z ∈ extra₂, ResidueField.map α z ∈ k₀) ∧
        (∀ l, ResidueField.map α (jetModelCoeffs D₂ l) ∈ k₀) ∧
        let S := transportPreimage ((ResidueField.map α).comp (residue O)) k₀
        (∀ z ∈ extra, z ∈ S) ∧
        TransportReferenceIntegral S x y P₁ q d.val e.val b.val m ∧
        TransportReferenceIntegral S x₂ y₂ p₂ q₂ d₂.val e₂.val b₂.val m ∧
          letI : Algebra S F := ((algebraMap O F).comp S.subtype).toAlgebra
          let δ := α.comp S.subtype
          ∃ (X X' : WeierstrassCurve.Affine S) (good : X.IsElliptic) (good' : X'.IsElliptic),
          letI := good
          letI := good'
          X.map S.subtype = T ∧ X'.map S.subtype = T' ∧
          let D₁ : WeierstrassCurve F := X.map (algebraMap S F)
          let D₁' : WeierstrassCurve F := X'.map (algebraMap S F)
          ∃ (hX : Z₀ = D₁) (hX' : Z₀' = D₁'),
          let u₁ := transportPullCast hX u
          let u₁' := transportPullCast hX' u'
          let ρ := transportPreimageMap ((ResidueField.map α).comp (residue O)) k₀
          X'.map ρ = X.map ρ ∧
          ∃ R : Subalgebra ℤ_[p] (traceTransportBall K), Module.Finite ℤ_[p] R ∧
          Module.Free ℤ_[p] R ∧
          ∃ compR : IsAdicComplete (Ideal.span {(p:R)}) R,
          letI := compR
          ∃ γ : R →+* k₀, Function.Surjective γ ∧ RingHom.ker γ = Ideal.span {(p:R)} ∧
          (∀ z, k₀.subtype (γ z) = residue (traceTransportBall K) z.val) ∧
          ∃ (J₀ : WeierstrassCurve R) (goodJ : J₀.IsElliptic),
          letI := goodJ
          J₀.map γ = X.map ρ ∧
          ∃ r : ℕ, Nat.card k₀ = p^r ∧ 1 < p^r ∧
          (∀ x : R, x^(p^r)-x ∈ Ideal.span {(p:R)}) ∧ ¬ IsUnit (p:R) ∧
          ∃ compM : IsAdicComplete (Ideal.span {(p:MvPowerSeries (Fin 5) R)}) (MvPowerSeries (Fin 5) R),
          letI := compM
          ∃ (hu : ¬ IsUnit (p:MvPowerSeries (Fin 5) R)) (hv : ¬ IsUnit (p:traceTransportBall K)),
          let f := (traceTransportBall K).subtype.comp R.val.toRingHom
          ∃ hf : ∀ x, ‖f x‖ ≤ 1, Function.Injective f ∧
          D₂.map (ResidueField.map α) = J₀.map ((residue (traceTransportBall K)).comp (f.codRestrict (traceTransportBall K) hf)) ∧
    let A := jetModelUniversal J₀
    let W := A.map (traceIntegralConstant f hf)
    let E := fun t : {x : (Fin 5) → K // ∀ i, ‖x i‖ < 1} => A.map (traceIntegralEval f hf t.val t.property)
    let M := fun i : (Fin 5) => (traceCompleteConnection A hu
      ((pderiv i : Derivation R (MvPowerSeries (Fin 5) R) (MvPowerSeries (Fin 5) R)).restrictScalars ℤ_[p])).map
        (MvPowerSeries.map f)
    ∃ P B : Matrix (Fin 2) (Fin 2) (MvPowerSeries (Fin 5) K),
      P.map constantCoeff = 1 ∧ B.map constantCoeff = 1 ∧ P * B = 1 ∧ B * P = 1 ∧
      (∀ i, P.map (pderiv i) = M i * P) ∧ (∀ i, B.map (pderiv i) = -(B * M i)) ∧
      (∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 (((p^r:ℕ) : ℝ) * d.degree) ∧
        ‖coeff d (B i j)‖ ≤ max 1 (((p^r:ℕ) : ℝ) * d.degree)) ∧
      ∃ k : TraceFrobRelated p r W W, ∃ U : Matrix (Fin 2) (Fin 2) K,
      U * (k.matrix hv).map (traceTransportBall K).subtype = 1 ∧
      (k.matrix hv).map (traceTransportBall K).subtype * U = 1 ∧
      ∃ s t : {x : Fin 5 → K // ∀ i, ‖x i‖ < 1},
        T.map α = E s ∧ T'.map α = E t ∧ X.map δ = E s ∧ X'.map δ = E t ∧
        (∀ k, s.val k = (traceTransportBall K).subtype (jetModelCoeffs (T.map α) k) -
          f (jetModelCoeffs J₀ k)) ∧
        (∀ k, t.val k = (traceTransportBall K).subtype (jetModelCoeffs (T'.map α) k) -
          f (jetModelCoeffs J₀ k)) ∧
      let L := traceGauge (transportShortEntry (E t)) * P.map (traceTransportValue t.val) *
        B.map (traceTransportValue s.val) * traceGauge (-transportShortEntry (E s))
      let C := traceGauge (transportShortEntry (E s)) * P.map (traceTransportValue s.val) *
        B.map (traceTransportValue t.val) * traceGauge (-transportShortEntry (E t))
      L * C = 1 ∧ C * L = 1 ∧ C = L⁻¹ ∧ C.det = 1 ∧


        ∀ (Z : ∀ n : ℕ,
          let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
          {X : Matrix (Fin 2) (Fin 2) (traceTransportBall K ⧸ J) //
            TransportReferenceValue (traceTransportPadicPD p _) p (n+1)
              (W.map (Ideal.Quotient.mk J)) X}),
        ∀    {VT ST UT ZT : Type} [CommRing VT] [CommRing ST]
      [CommRing UT] [CommRing ZT]
      [Algebra (↥S) VT] [Algebra (↥S) ST]
      [Algebra (↥S) UT] [Algebra (↥S) ZT]
      [Algebra X.CoordinateRing ST] [Algebra (pdInfinityRing X) ST] [Algebra VT ST] [Algebra (pdAffineIntersection X) ST] [Algebra (pdInfinityRing X) VT]
      [IsScalarTower (↥S) X.CoordinateRing ST] [IsScalarTower (↥S) (pdInfinityRing X) ST] [IsScalarTower (↥S) VT ST]
      [IsScalarTower (↥S) (pdAffineIntersection X) ST] [IsScalarTower (↥S) (pdInfinityRing X) VT]
      [IsScalarTower X.CoordinateRing (pdAffineIntersection X) ST] [IsScalarTower (pdInfinityRing X) (pdAffineIntersection X) ST] [IsScalarTower (pdInfinityRing X) VT ST]
      [Algebra VT ZT] [Algebra X.CoordinateRing ZT] [Algebra UT ZT] [Algebra ST ZT] [Algebra X.CoordinateRing UT]
      [IsScalarTower (↥S) VT ZT] [IsScalarTower (↥S) X.CoordinateRing ZT] [IsScalarTower (↥S) UT ZT]
      [IsScalarTower (↥S) ST ZT] [IsScalarTower (↥S) X.CoordinateRing UT]
      [IsScalarTower VT ST ZT] [IsScalarTower X.CoordinateRing ST ZT] [IsScalarTower X.CoordinateRing UT ZT]
  (aT bT : (pdInfinityRing X)) (cT dT : X.CoordinateRing)
      [IsLocalization.Away aT (pdAffineIntersection X)] [IsLocalization.Away bT VT]
      [IsLocalization.Away (aT*bT) ST] [IsLocalization.Away (algebraMap (pdInfinityRing X) VT aT) ST]
      [IsLocalization.Away cT ST] [IsLocalization.Away dT UT]
      [IsLocalization.Away (cT*dT) ZT] [IsLocalization.Away (algebraMap X.CoordinateRing UT cT) ZT]
    (habT : IsCoprime aT bT) (hcdT : IsCoprime cT dT)
    (fT : X.CoordinateRing →ₐ[(↥S)] UT) (gT : (pdInfinityRing X) →ₐ[(↥S)] VT) (hT : (pdAffineIntersection X) →ₐ[(↥S)] ZT)
    (hfT : ∀ x, hT (algebraMap X.CoordinateRing (pdAffineIntersection X) x) = algebraMap UT ZT (fT x))
    (hgT : ∀ y, hT (algebraMap (pdInfinityRing X) (pdAffineIntersection X) y) = algebraMap VT ZT (gT y))
          (j : UT →ₐ[(↥S)] D₁.toAffine.FunctionField),
          (∀ x, j (fT x) = u₁ (algebraMap D₁.toAffine.CoordinateRing D₁.toAffine.FunctionField ((traceCurveExtension X F).affine x))) →
          (∀ x, j (algebraMap X.CoordinateRing UT x) = algebraMap D₁.toAffine.CoordinateRing D₁.toAffine.FunctionField ((traceCurveExtension X F).affine x)) →
          let X₀ := transportLiftMatrix (traceTransportBasis X).equiv (traceTransportBasis X).equiv
            (transportDoublePull (↥S) X.CoordinateRing (pdInfinityRing X) (pdAffineIntersection X)
              VT ST UT ZT aT bT cT dT habT hcdT fT gT hT hfT hgT)
          (∀ᶠ m : ℕ in atTop, (∀ n : ℕ,
            let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
            let π := Ideal.Quotient.mk J
            letI : Algebra (↥S) (traceTransportBall K ⧸ J) := (π.comp δ).toAlgebra
            TransportDoubleSource (traceTransportPadicPD p _) (n+1)
              (X.map (algebraMap (↥S) (traceTransportBall K ⧸ J))) (W.map π) p (r*m)
              (X₀.map (algebraMap (↥S) (traceTransportBall K ⧸ J))) (Z n).val)) →
        ∀    {VT' ST' UT' ZT' : Type} [CommRing VT'] [CommRing ST']
      [CommRing UT'] [CommRing ZT']
      [Algebra (↥S) VT'] [Algebra (↥S) ST']
      [Algebra (↥S) UT'] [Algebra (↥S) ZT']
      [Algebra X'.CoordinateRing ST'] [Algebra (pdInfinityRing X') ST'] [Algebra VT' ST'] [Algebra (pdAffineIntersection X') ST'] [Algebra (pdInfinityRing X') VT']
      [IsScalarTower (↥S) X'.CoordinateRing ST'] [IsScalarTower (↥S) (pdInfinityRing X') ST'] [IsScalarTower (↥S) VT' ST']
      [IsScalarTower (↥S) (pdAffineIntersection X') ST'] [IsScalarTower (↥S) (pdInfinityRing X') VT']
      [IsScalarTower X'.CoordinateRing (pdAffineIntersection X') ST'] [IsScalarTower (pdInfinityRing X') (pdAffineIntersection X') ST'] [IsScalarTower (pdInfinityRing X') VT' ST']
      [Algebra VT' ZT'] [Algebra X'.CoordinateRing ZT'] [Algebra UT' ZT'] [Algebra ST' ZT'] [Algebra X'.CoordinateRing UT']
      [IsScalarTower (↥S) VT' ZT'] [IsScalarTower (↥S) X'.CoordinateRing ZT'] [IsScalarTower (↥S) UT' ZT']
      [IsScalarTower (↥S) ST' ZT'] [IsScalarTower (↥S) X'.CoordinateRing UT']
      [IsScalarTower VT' ST' ZT'] [IsScalarTower X'.CoordinateRing ST' ZT'] [IsScalarTower X'.CoordinateRing UT' ZT']
  (aT' bT' : (pdInfinityRing X')) (cT' dT' : X'.CoordinateRing)
      [IsLocalization.Away aT' (pdAffineIntersection X')] [IsLocalization.Away bT' VT']
      [IsLocalization.Away (aT'*bT') ST'] [IsLocalization.Away (algebraMap (pdInfinityRing X') VT' aT') ST']
      [IsLocalization.Away cT' ST'] [IsLocalization.Away dT' UT']
      [IsLocalization.Away (cT'*dT') ZT'] [IsLocalization.Away (algebraMap X'.CoordinateRing UT' cT') ZT']
    (habT' : IsCoprime aT' bT') (hcdT' : IsCoprime cT' dT')
    (fT' : X'.CoordinateRing →ₐ[(↥S)] UT') (gT' : (pdInfinityRing X') →ₐ[(↥S)] VT') (hT' : (pdAffineIntersection X') →ₐ[(↥S)] ZT')
    (hfT' : ∀ x, hT' (algebraMap X'.CoordinateRing (pdAffineIntersection X') x) = algebraMap UT' ZT' (fT' x))
    (hgT' : ∀ y, hT' (algebraMap (pdInfinityRing X') (pdAffineIntersection X') y) = algebraMap VT' ZT' (gT' y))
          (j' : UT' →ₐ[(↥S)] D₁'.toAffine.FunctionField),
          (∀ x, j' (fT' x) = u₁' (algebraMap D₁'.toAffine.CoordinateRing D₁'.toAffine.FunctionField ((traceCurveExtension X' F).affine x))) →
          (∀ x, j' (algebraMap X'.CoordinateRing UT' x) = algebraMap D₁'.toAffine.CoordinateRing D₁'.toAffine.FunctionField ((traceCurveExtension X' F).affine x)) →
          let X₀' := transportLiftMatrix (traceTransportBasis X').equiv (traceTransportBasis X').equiv
            (transportDoublePull (↥S) X'.CoordinateRing (pdInfinityRing X') (pdAffineIntersection X')
              VT' ST' UT' ZT' aT' bT' cT' dT' habT' hcdT' fT' gT' hT' hfT' hgT')
          (∀ᶠ m : ℕ in atTop, (∀ n : ℕ,
            let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
            let π := Ideal.Quotient.mk J
            letI : Algebra (↥S) (traceTransportBall K ⧸ J) := (π.comp δ).toAlgebra
            TransportDoubleSource (traceTransportPadicPD p _) (n+1)
              (X'.map (algebraMap (↥S) (traceTransportBall K ⧸ J))) (W.map π) p (r*m)
              (X₀'.map (algebraMap (↥S) (traceTransportBall K ⧸ J))) (Z n).val)) →
          C⁻¹ * P₀.map ι * C = P₀'.map ι) (hZ : TransportShiftDescent (p:=p) O ι α T T' D₂ P₀ P₀' (Z₀:=Z₀) (Z₀':=Z₀') u u' x y x₂ y₂ P₁ q p₂ q₂ x₃ y₃ extra extra₂ f g f₂ g₂) :
    TransportShiftConclusion (p:=p) O ι α T T' D₂ P₀ P₀' Z₀ Z₀' extra extra₂ := by
  letI := transport_ball_algebra p K
  unfold TransportShiftConclusion
  unfold TransportShiftDescent at hZ
  refine h.elim fun d step0 => ?_
  refine step0.elim fun d₂ step1 => ?_
  refine step1.elim fun b step2 => ?_
  refine step2.elim fun b₂ step3 => ?_
  refine step3.elim fun e step4 => ?_
  refine step4.elim fun e₂ step5 => ?_
  refine step5.elim fun m step6 => ?_
  refine step6.elim fun fd step7 => ?_
  refine step7.elim fun nd step8 => ?_
  refine step8.elim fun gb step9 => ?_
  refine step9.elim fun fe step10 => ?_
  refine step10.elim fun k₀ step11 => ⟨k₀,?_⟩
  refine step11.elim fun fin step12 => ⟨fin,?_⟩
  refine step12.elim fun sur step13 => ⟨sur,?_⟩
  refine step13.elim fun ext₂ step14 => ⟨ext₂,?_⟩
  refine step14.elim fun coeffs step15 => ⟨coeffs,?_⟩
  refine step15.elim fun ext₁ step16 => ⟨ext₁,?_⟩
  refine step16.elim fun given step17 => ?_
  refine step17.elim fun given₂ step18 => ?_
  refine step18.elim fun X step19 => ⟨X,?_⟩
  refine step19.elim fun X' step20 => ⟨X',?_⟩
  refine step20.elim fun good step21 => ⟨good,?_⟩
  refine step21.elim fun good' step22 => ⟨good',?_⟩
  refine step22.elim fun eqX step23 => ⟨eqX,?_⟩
  refine step23.elim fun eqX' step24 => ⟨eqX',?_⟩
  refine step24.elim fun hX step25 => ⟨hX,?_⟩
  refine step25.elim fun hX' step26 => ⟨hX',?_⟩
  refine step26.elim fun eqρ step27 => ⟨eqρ,?_⟩
  refine step27.elim fun R step28 => ⟨R,?_⟩
  refine step28.elim fun finit step29 => ⟨finit,?_⟩
  refine step29.elim fun free step30 => ⟨free,?_⟩
  refine step30.elim fun compR step31 => ⟨compR,?_⟩
  refine step31.elim fun γ step32 => ⟨γ,?_⟩
  refine step32.elim fun surγ step33 => ⟨surγ,?_⟩
  refine step33.elim fun kerγ step34 => ⟨kerγ,?_⟩
  refine step34.elim fun red step35 => ⟨red,?_⟩
  refine step35.elim fun J₀ step36 => ⟨J₀,?_⟩
  refine step36.elim fun goodJ step37 => ⟨goodJ,?_⟩
  refine step37.elim fun hj step38 => ⟨hj,?_⟩
  refine step38.elim fun r step39 => ⟨r,?_⟩
  refine step39.elim fun card step40 => ⟨card,?_⟩
  refine step40.elim fun hq step41 => ⟨hq,?_⟩
  have close := hZ d d₂ b b₂ e e₂ m fd nd gb fe k₀ fin sur ext₂ coeffs ext₁ given given₂ X X' good good' eqX eqX' hX hX' eqρ R finit free compR γ surγ kerγ red J₀ goodJ hj r card hq
  refine step41.elim fun hc rest0 => ⟨hc,?_⟩
  refine rest0.elim fun hx rest1 => ⟨hx,?_⟩
  refine rest1.elim fun compM rest2 => ⟨compM,?_⟩
  refine rest2.elim fun hu rest3 => ⟨hu,?_⟩
  refine rest3.elim fun hv rest4 => ⟨hv,?_⟩
  refine rest4.elim fun hf rest5 => ⟨hf,?_⟩
  refine rest5.elim fun inj rest6 => ⟨inj,?_⟩
  refine rest6.elim fun align rest7 => ⟨align,?_⟩
  refine rest7.elim fun P rest8 => ⟨P,?_⟩
  refine rest8.elim fun B rest9 => ⟨B,?_⟩
  refine rest9.elim fun p0 rest10 => ⟨p0,?_⟩
  refine rest10.elim fun b0 rest11 => ⟨b0,?_⟩
  refine rest11.elim fun pb rest12 => ⟨pb,?_⟩
  refine rest12.elim fun bp rest13 => ⟨bp,?_⟩
  refine rest13.elim fun dp rest14 => ⟨dp,?_⟩
  refine rest14.elim fun db rest15 => ⟨db,?_⟩
  refine rest15.elim fun bnd rest16 => ⟨bnd,?_⟩
  refine rest16.elim fun k rest17 => ⟨k,?_⟩
  refine rest17.elim fun U rest18 => ⟨U,?_⟩
  refine rest18.elim fun inv rest19 => ⟨inv,?_⟩
  refine rest19.elim fun inv' rest20 => ⟨inv',?_⟩
  refine rest20.elim fun s rest21 => ⟨s,?_⟩
  refine rest21.elim fun t rest22 => ⟨t,?_⟩
  refine rest22.elim fun has rest23 => ⟨has,?_⟩
  refine rest23.elim fun has' rest24 => ⟨has',?_⟩
  refine rest24.elim fun hasX rest25 => ⟨hasX,?_⟩
  refine rest25.elim fun hasX' rest26 => ⟨hasX',?_⟩
  refine rest26.elim fun coord rest27 => ⟨coord,?_⟩
  refine rest27.elim fun coord' rest28 => ⟨coord',?_⟩
  refine rest28.elim fun lc rest29 => ⟨lc,?_⟩
  refine rest29.elim fun cl rest30 => ⟨cl,?_⟩
  refine rest30.elim fun ci rest31 => ⟨ci,?_⟩
  refine rest31.elim fun cd rest32 => ⟨cd,?_⟩
  exact close hf _ rest32
#print axioms transport_shift_conclude
end Q484.Crystal
