import Q484.CrystalFull.TransportLiftShiftCoords
import Q484.CrystalFull.TransportLiftVerticalPair
namespace Q484.Crystal
open MvPowerSeries Filter IsLocalRing Q484.CrystalFull
variable {K : Type} [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K]
    {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 18000000

set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
def TransportLiftShiftOutput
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
    (extra : Finset O) (extra₂ : Finset (ResidueField O)) : Prop :=
    letI := transport_ball_algebra p K
    let R := Algebra.adjoin (↥O) ({x,y} : Set M)
    let S := Algebra.adjoin (↥O) ({x/y,y⁻¹} : Set M)
    let Y : R := ⟨y,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    let z : S := ⟨y⁻¹,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    let R₂ := Algebra.adjoin (↥O) ({x₂,y₂} : Set M₂)
    let S₂ := Algebra.adjoin (↥O) ({x₂/y₂,y₂⁻¹} : Set M₂)
    let Y₂ : R₂ := ⟨y₂,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    let z₂ : S₂ := ⟨y₂⁻¹,Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
    ∀ (f : R →+* Algebra.adjoin (ResidueField O) ({x₃,y₃} : Set K₃))
      (g : S →+* Algebra.adjoin (ResidueField O) ({x₃/y₃,y₃⁻¹} : Set K₃)),
    Function.Surjective f → RingHom.ker f ≤ Ideal.map (algebraMap (↥O) R) (IsLocalRing.maximalIdeal (↥O)) →
    (f Y : K₃) = y₃ → (g z : K₃) = y₃⁻¹ → Function.Surjective g →
    (∀ (n : ℕ) (a : R) (b : S), (a:M) = y^n*(b:M) → (f a : K₃) = y₃^n*(g b : K₃)) →
    ∀ (f₂ : R₂ →+* Algebra.adjoin (ResidueField O) ({x₃,y₃} : Set K₃))
      (g₂ : S₂ →+* Algebra.adjoin (ResidueField O) ({x₃/y₃,y₃⁻¹} : Set K₃)),
    Function.Surjective f₂ → RingHom.ker f₂ ≤ Ideal.map (algebraMap (↥O) R₂) (IsLocalRing.maximalIdeal (↥O)) →
    (f₂ Y₂ : K₃) = y₃ → (g₂ z₂ : K₃) = y₃⁻¹ → Function.Surjective g₂ →
    (∀ (n : ℕ) (a : R₂) (b₂ : S₂), (a:M₂) = y₂^n*(b₂:M₂) → (f₂ a : K₃) = y₃^n*(g₂ b₂ : K₃)) →
    let j := (Algebra.adjoin (ResidueField O) ({x₃,y₃} : Set K₃)).val.toRingHom
    ∀ (t : K₃), TransportAt (j.comp f) q t → TransportAt (j.comp f₂) q₂ t →
    (∃ d e : R, d.val+y*e.val = 1 ∧ d.val*P₁ ∈ R ∧ d.val*q ∈ R ∧
      e.val*(P₁/q) ∈ R ∧ e.val*q⁻¹ ∈ R) →
    (∃ v : S, (1+v.val*y⁻¹)*(P₁/q) ∈ S ∧ (1+v.val*y⁻¹)*q⁻¹ ∈ S) →
    (∃ d e : R₂, d.val+y₂*e.val = 1 ∧ d.val*p₂ ∈ R₂ ∧ d.val*q₂ ∈ R₂ ∧
      e.val*(p₂/q₂) ∈ R₂ ∧ e.val*q₂⁻¹ ∈ R₂) →
    (∃ v : S₂, (1+v.val*y₂⁻¹)*(p₂/q₂) ∈ S₂ ∧ (1+v.val*y₂⁻¹)*q₂⁻¹ ∈ S₂) →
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
          C⁻¹ * P₀.map ι * C = P₀'.map ι

theorem transport_lift_shift_pair
    (hπ : ‖(p:K)‖ = 1/(p:ℝ))
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F)
    [CharP (ResidueField O) p] [Algebra (ZMod p) (ResidueField O)] [Algebra.IsAlgebraic (ZMod p) (ResidueField O)]
    (ι : F →+* K) (α : O →+* traceTransportBall K)
    (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap O F))
    [IsLocalHom α]
    (H H' : WeierstrassCurve O) [H.IsElliptic] [H'.IsElliptic]
    (D : WeierstrassCurve (ResidueField O)) [D.IsElliptic]
    (red : H.map (residue O) = D) (red' : H'.map (residue O) = D)
    (E E' : WeierstrassCurve F) [E.IsElliptic] [E'.IsElliptic]
    (gen : H.map (algebraMap O F) = E) (gen' : H'.map (algebraMap O F) = E')
    [DecidableEq E.toAffine.FunctionField] [DecidableEq E'.toAffine.FunctionField]
    (A : TraceAtlas E.toAffine) (A' : TraceAtlas E'.toAffine)
    (a : AddMonoid.End E.toAffine.Point) (a' : AddMonoid.End E'.toAffine.Point)
    (V V' : Bool × Bool → MvPolynomial Bool F)
    (ga : represents E V a) (ga' : represents E' V' a')
    (P₀ P₀' : Matrix (Fin 2) (Fin 2) F)
    (act : LiftShortAction E a P₀) (act' : LiftShortAction E' a' P₀')
    (w : E.toAffine.FunctionField →ₐ[F] E.toAffine.FunctionField)
    (w' : E'.toAffine.FunctionField →ₐ[F] E'.toAffine.FunctionField)
    (hw : tracePullEval A a w) (hw' : tracePullEval A' a' w') (c : O) :
    letI := transport_ball_algebra p K
    let T := transportVertical c • H
    let T' := transportVertical c • H'
    let D₂ := transportVertical (residue O c) • D
    let Z₀ : WeierstrassCurve F := T.map (algebraMap O F)
    let Z₀' : WeierstrassCurve F := T'.map (algebraMap O F)
    ∃ (m₀ : Z₀.toAffine.FunctionField ≃ₐ[F] E.toAffine.FunctionField)
      (m₀' : Z₀'.toAffine.FunctionField ≃ₐ[F] E'.toAffine.FunctionField)
      (b : AddMonoid.End Z₀.toAffine.Point) (b' : AddMonoid.End Z₀'.toAffine.Point),
      LiftShortAction Z₀ b P₀ ∧ LiftShortAction Z₀' b' P₀' ∧
      m₀ (traceGenericX Z₀.toAffine) = traceGenericX E.toAffine ∧
      m₀ (traceGenericY Z₀.toAffine) = traceGenericY E.toAffine -
        algebraMap F E.toAffine.FunctionField (algebraMap O F c) ∧
      m₀' (traceGenericX Z₀'.toAffine) = traceGenericX E'.toAffine ∧
      m₀' (traceGenericY Z₀'.toAffine) = traceGenericY E'.toAffine -
        algebraMap F E'.toAffine.FunctionField (algebraMap O F c) ∧
      (∀ [DecidableEq Z₀.toAffine.FunctionField] (B : TraceAtlas Z₀.toAffine)
        (u : Z₀.toAffine.FunctionField →ₐ[F] Z₀.toAffine.FunctionField),
        tracePullEval B b u → w.comp m₀.toAlgHom = m₀.toAlgHom.comp u) ∧
      (∀ [DecidableEq Z₀'.toAffine.FunctionField] (B : TraceAtlas Z₀'.toAffine)
        (u : Z₀'.toAffine.FunctionField →ₐ[F] Z₀'.toAffine.FunctionField),
        tracePullEval B b' u → w'.comp m₀'.toAlgHom = m₀'.toAlgHom.comp u) ∧
        ∃ (_ : DecidableEq Z₀.toAffine.FunctionField) (atlas : TraceAtlas Z₀.toAffine)
          (u : Z₀.toAffine.FunctionField →ₐ[F] Z₀.toAffine.FunctionField)
          (G : Module.End F (transportH1 Z₀)), tracePullEval atlas b u ∧ transportCohomRealizes Z₀ Z₀ u G ∧
        ∃ (_ : DecidableEq Z₀'.toAffine.FunctionField) (atlas' : TraceAtlas Z₀'.toAffine)
          (u' : Z₀'.toAffine.FunctionField →ₐ[F] Z₀'.toAffine.FunctionField)
          (G' : Module.End F (transportH1 Z₀')), tracePullEval atlas' b' u' ∧ transportCohomRealizes Z₀' Z₀' u' G' ∧
      let M := E.toAffine.FunctionField
      let M₂ := E'.toAffine.FunctionField
      let K₃ := D.toAffine.FunctionField
      letI : Algebra O M := ((algebraMap F M).comp (algebraMap O F)).toAlgebra
      letI : Algebra O M₂ := ((algebraMap F M₂).comp (algebraMap O F)).toAlgebra
      let x := traceGenericX E.toAffine
      let y := traceGenericY E.toAffine - algebraMap F M (algebraMap O F c)
      let x₂ := traceGenericX E'.toAffine
      let y₂ := traceGenericY E'.toAffine - algebraMap F M₂ (algebraMap O F c)
      let x₃ := traceGenericX D.toAffine
      let y₃ := traceGenericY D.toAffine - algebraMap (ResidueField O) K₃ (residue O c)
      ∀ extra₂, TransportLiftShiftOutput (p:=p) O ι α T T' D₂ P₀ P₀' (Z₀:=Z₀) (Z₀':=Z₀')
        u u' x y x₂ y₂ (w x) (w y) (w' x₂) (w' y₂) x₃ y₃ {c} extra₂ := by
  letI := transport_ball_algebra p K
  intro T T' D₂ Z₀ Z₀'
  have data := transport_lift_vertical_pair hπ O ι α hvα H H' D red red' E E' gen gen'
    A A' a a' V V' ga ga' P₀ P₀' act act' w w' hw hw' c
  refine Exists.imp (fun m₀ h0 => ?_) data
  refine Exists.imp (fun m₀₂ h1 => ?_) h0
  refine Exists.imp (fun b h2 => ?_) h1
  refine Exists.imp (fun b₂ h3 => ?_) h2
  refine And.imp_right (fun h4 => ?_) h3
  refine And.imp_right (fun h5 => ?_) h4
  refine And.imp_right (fun h6 => ?_) h5
  refine And.imp_right (fun h7 => ?_) h6
  refine And.imp_right (fun h8 => ?_) h7
  refine And.imp_right (fun h9 => ?_) h8
  refine And.imp_right (fun h10 => ?_) h9
  refine And.imp_right (fun h11 => ?_) h10
  refine Exists.imp (fun dec h12 => ?_) h11
  refine Exists.imp (fun atlas h13 => ?_) h12
  refine Exists.imp (fun u h14 => ?_) h13
  refine Exists.imp (fun G h15 => ?_) h14
  refine And.imp_right (fun h16 => ?_) h15
  refine And.imp_right (fun h17 => ?_) h16
  refine Exists.imp (fun dec₂ h18 => ?_) h17
  refine Exists.imp (fun atlas₂ h19 => ?_) h18
  refine Exists.imp (fun u₂ h20 => ?_) h19
  refine Exists.imp (fun G₂ h21 => ?_) h20
  refine And.imp_right (fun h22 => ?_) h21
  refine And.imp_right (fun h23 => ?_) h22
  intro M M₂ K₃ x y x₂ y₂ x₃ y₃ extra₂
  letI : Algebra O M := ((algebraMap F M).comp (algebraMap O F)).toAlgebra
  letI : Algebra O M₂ := ((algebraMap F M₂).comp (algebraMap O F)).toAlgebra
  obtain ⟨ψ,ox,oy,_,eq⟩ := transport_shift_laurent D (residue O c)
  obtain ⟨hy,nq,hx3⟩ := transport_shift_generic O H E gen c w
  obtain ⟨hy₂,nq₂,hx4⟩ := transport_shift_generic O H' E' gen' c w'
  exact h23 x y x₂ y₂ (w x) (w y) (w' x₂) (w' y₂) x₃ y₃ {c} extra₂ ψ ox oy eq hy hx3 hy₂ hx4 nq nq₂
#print axioms transport_lift_shift_pair
end Q484.Crystal
