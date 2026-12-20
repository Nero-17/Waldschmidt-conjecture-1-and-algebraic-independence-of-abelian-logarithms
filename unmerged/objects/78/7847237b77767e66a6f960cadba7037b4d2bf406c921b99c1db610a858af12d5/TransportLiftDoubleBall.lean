import Q484.CrystalFull.TransportLiftDoubleReduced
import Q484.CrystalFull.TransportDoubleBall
namespace Q484.Crystal
open MvPowerSeries Filter
universe u
variable {R K σ : Type u} [CommRing R] [IsDomain R] [CharZero R] [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] [Fintype σ]
    {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries σ R)}) (MvPowerSeries σ R)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 5500000

theorem transport_lift_double_ball
    {F : Type u} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F] (ι : F →+* K)
    (A : WeierstrassCurve.Affine (MvPowerSeries σ R)) [A.IsElliptic]
    (hq : 1 < p^r) (hc : ∀ x : R, x^(p^r)-x ∈ Ideal.span {(p:R)})
    (hx : ¬ IsUnit (p:R))
    (hu : ¬ IsUnit (p:MvPowerSeries σ R)) (hv : ¬ IsUnit (p:traceTransportBall K))
    (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hp : 1 < (p:ℝ)) (hπ : ‖(p:K)‖ = 1/(p:ℝ)) :
    let W := A.map (traceIntegralConstant f hf)
    let E := fun t : {x : σ → K // ∀ i, ‖x i‖ < 1} => A.map (traceIntegralEval f hf t.val t.property)
    let M := fun i : σ => (traceCompleteConnection A hu
      ((pderiv i : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)).restrictScalars ℤ_[p])).map
        (MvPowerSeries.map f)
    ∃ P B : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K),
      P.map constantCoeff = 1 ∧ B.map constantCoeff = 1 ∧ P * B = 1 ∧ B * P = 1 ∧
      (∀ i, P.map (pderiv i) = M i * P) ∧ (∀ i, B.map (pderiv i) = -(B * M i)) ∧
      (∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 (((p^r:ℕ) : ℝ) * d.degree) ∧
        ‖coeff d (B i j)‖ ≤ max 1 (((p^r:ℕ) : ℝ) * d.degree)) ∧
      ∃ k : TraceFrobRelated p r W W, ∃ U : Matrix (Fin 2) (Fin 2) K,
      U * (k.matrix hv).map (traceTransportBall K).subtype = 1 ∧
      (k.matrix hv).map (traceTransportBall K).subtype * U = 1 ∧
      ∀ s t : {x : σ → K // ∀ i, ‖x i‖ < 1},
      let L := traceGauge (transportShortEntry (E t)) * P.map (traceTransportValue t.val) *
        B.map (traceTransportValue s.val) * traceGauge (-transportShortEntry (E s))
      let C := traceGauge (transportShortEntry (E s)) * P.map (traceTransportValue s.val) *
        B.map (traceTransportValue t.val) * traceGauge (-transportShortEntry (E t))
      L * C = 1 ∧ C * L = 1 ∧ C = L⁻¹ ∧ C.det = 1 ∧


      ∀ {RA : Type u} [CommRing RA] [Algebra RA F] (α : RA →+* traceTransportBall K)
        (A₀ : WeierstrassCurve.Affine RA) [A₀.IsElliptic],
        A₀.map α = E s → (traceTransportBall K).subtype.comp α = ι.comp (algebraMap RA F) →
        let D : WeierstrassCurve F := A₀.map (algebraMap RA F)
        ∀ (a : AddMonoid.End D.toAffine.Point)
        (Q : Matrix (Fin 2) (Fin 2) F), Q484.CrystalFull.LiftShortAction D a Q →
        ∃ (_ : DecidableEq D.toAffine.FunctionField) (atlas : TraceAtlas D.toAffine)
          (u : D.toAffine.FunctionField →ₐ[F] D.toAffine.FunctionField)
          (G : Module.End F (transportH1 D)), tracePullEval atlas a u ∧ transportCohomRealizes D D u G ∧
        ∀ {RW : Type u} [CommRing RW] (β : RW →+* traceTransportBall K)
          (W₀ : WeierstrassCurve.Affine RW) [W₀.IsElliptic]
          (Y₀ : Matrix (Fin 2) (Fin 2) RW)
   {VA₀ SA₀ UA₀ ZA₀ : Type u} [CommRing VA₀] [CommRing SA₀]
      [CommRing UA₀] [CommRing ZA₀]
      [Algebra RA VA₀] [Algebra RA SA₀]
      [Algebra RA UA₀] [Algebra RA ZA₀]
      [Algebra A₀.CoordinateRing SA₀] [Algebra (pdInfinityRing A₀) SA₀] [Algebra VA₀ SA₀] [Algebra (pdAffineIntersection A₀) SA₀] [Algebra (pdInfinityRing A₀) VA₀]
      [IsScalarTower RA A₀.CoordinateRing SA₀] [IsScalarTower RA (pdInfinityRing A₀) SA₀] [IsScalarTower RA VA₀ SA₀]
      [IsScalarTower RA (pdAffineIntersection A₀) SA₀] [IsScalarTower RA (pdInfinityRing A₀) VA₀]
      [IsScalarTower A₀.CoordinateRing (pdAffineIntersection A₀) SA₀] [IsScalarTower (pdInfinityRing A₀) (pdAffineIntersection A₀) SA₀] [IsScalarTower (pdInfinityRing A₀) VA₀ SA₀]
      [Algebra VA₀ ZA₀] [Algebra A₀.CoordinateRing ZA₀] [Algebra UA₀ ZA₀] [Algebra SA₀ ZA₀] [Algebra A₀.CoordinateRing UA₀]
      [IsScalarTower RA VA₀ ZA₀] [IsScalarTower RA A₀.CoordinateRing ZA₀] [IsScalarTower RA UA₀ ZA₀]
      [IsScalarTower RA SA₀ ZA₀] [IsScalarTower RA A₀.CoordinateRing UA₀]
      [IsScalarTower VA₀ SA₀ ZA₀] [IsScalarTower A₀.CoordinateRing SA₀ ZA₀] [IsScalarTower A₀.CoordinateRing UA₀ ZA₀]
  (aA₀ bA₀ : (pdInfinityRing A₀)) (cA₀ dA₀ : A₀.CoordinateRing)
      [IsLocalization.Away aA₀ (pdAffineIntersection A₀)] [IsLocalization.Away bA₀ VA₀]
      [IsLocalization.Away (aA₀*bA₀) SA₀] [IsLocalization.Away (algebraMap (pdInfinityRing A₀) VA₀ aA₀) SA₀]
      [IsLocalization.Away cA₀ SA₀] [IsLocalization.Away dA₀ UA₀]
      [IsLocalization.Away (cA₀*dA₀) ZA₀] [IsLocalization.Away (algebraMap A₀.CoordinateRing UA₀ cA₀) ZA₀]
    (habA₀ : IsCoprime aA₀ bA₀) (hcdA₀ : IsCoprime cA₀ dA₀)
    (fA₀ : A₀.CoordinateRing →ₐ[RA] UA₀) (gA₀ : (pdInfinityRing A₀) →ₐ[RA] VA₀) (hA₀ : (pdAffineIntersection A₀) →ₐ[RA] ZA₀)
    (hfA₀ : ∀ x, hA₀ (algebraMap A₀.CoordinateRing (pdAffineIntersection A₀) x) = algebraMap UA₀ ZA₀ (fA₀ x))
    (hgA₀ : ∀ y, hA₀ (algebraMap (pdInfinityRing A₀) (pdAffineIntersection A₀) y) = algebraMap VA₀ ZA₀ (gA₀ y))
          (j : UA₀ →ₐ[RA] D.toAffine.FunctionField),
          (∀ x, j (fA₀ x) = u (algebraMap D.toAffine.CoordinateRing D.toAffine.FunctionField ((traceCurveExtension A₀ F).affine x))) →
          (∀ x, j (algebraMap A₀.CoordinateRing UA₀ x) = algebraMap D.toAffine.CoordinateRing D.toAffine.FunctionField ((traceCurveExtension A₀ F).affine x)) →
          W₀.map β = W →
          let X₀ := transportLiftMatrix (traceTransportBasis A₀).equiv (traceTransportBasis A₀).equiv
            (transportDoublePull RA A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀)
              VA₀ SA₀ UA₀ ZA₀ aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀)
          (∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
            let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
            letI : Algebra RA (traceTransportBall K ⧸ J) := ((Ideal.Quotient.mk J).comp α).toAlgebra
            letI : Algebra RW (traceTransportBall K ⧸ J) := ((Ideal.Quotient.mk J).comp β).toAlgebra
            ∀ H : TraceFrobAction (traceTransportPadicPD p (traceTransportBall K ⧸ J)) (p^(n+1))
              (A₀.map (algebraMap RA (traceTransportBall K ⧸ J)))
              (W₀.map (algebraMap RW (traceTransportBall K ⧸ J))) (p^(r*m)),
            TransportLiftDiagram H (X₀.map (algebraMap RA (traceTransportBall K ⧸ J)))
              (Y₀.map (algebraMap RW (traceTransportBall K ⧸ J)))) →
          C⁻¹ * Q.map ι * C = traceGauge (transportShortEntry (E t)) * P.map (traceTransportValue t.val) *
            (Y₀.map β).map (traceTransportBall K).subtype * B.map (traceTransportValue t.val) * traceGauge (-transportShortEntry (E t)) := by
  intro W E M
  obtain ⟨P,B,p0,b0,pb,bp,dp,db,bnd,k,U,inv,right,ev⟩ :=
    transport_lift_double_reduced ι A hq hc hx hu hv f hf inj hp hπ
  refine ⟨P,B,p0,b0,pb,bp,dp,db,bnd,k,U,inv,right,?_⟩
  intro s t L C
  obtain ⟨lc,cl,ci,cd,eq⟩ := ev s t
  refine ⟨lc,cl,ci,cd,?_⟩
  intro RA _ _ α A₀ _ ha hvα D a Q hQ
  have hb : ι D.b₂ = ((E s).a₁:K)^2 + 4*((E s).a₂:K) := by
    rw [← ha]
    have h1 := DFunLike.congr_fun hvα A₀.a₁
    have h2 := DFunLike.congr_fun hvα A₀.a₂
    change (α A₀.a₁ : K) = ι (algebraMap RA F A₀.a₁) at h1
    change (α A₀.a₂ : K) = ι (algebraMap RA F A₀.a₂) at h2
    change ι ((algebraMap RA F A₀.a₁)^2 + 4 * algebraMap RA F A₀.a₂) =
      (α A₀.a₁ : K)^2 + 4 * (α A₀.a₂ : K)
    rw [map_add,map_pow,map_mul,map_ofNat,h1,h2]
  obtain ⟨inst,atlas,u,G,hg,hG,hmap⟩ := eq D a Q hQ hb
  refine ⟨inst,atlas,u,G,hg,hG,?_⟩
  intro RW _ β W₀ _ Y₀ VA₀ SA₀ UA₀ ZA₀
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ aA₀ bA₀ cA₀ dA₀ _ _ _ _ _ _ _ _ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀ j hjf hj hw X₀ h
  refine hmap α β A₀ W₀ X₀ Y₀ ha hw ?_ h
  exact transport_double_ball (S:=SA₀) A₀ aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀ j u hjf hj G hG ι α hvα
#print axioms transport_lift_double_ball
end Q484.Crystal
