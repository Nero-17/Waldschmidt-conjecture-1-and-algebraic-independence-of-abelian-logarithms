import Q484.CrystalFull.TransportSourceActual
import Q484.CrystalFull.TransportPreimageChanged
namespace Q484.Crystal
universe u
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency true

noncomputable def transportPullCast {F : Type u} [Field F] {D Y : WeierstrassCurve F}
    (h : D = Y) (u : D.toAffine.FunctionField →ₐ[F] D.toAffine.FunctionField) :
    Y.toAffine.FunctionField →ₐ[F] Y.toAffine.FunctionField := by
  subst Y
  exact u

private theorem transport_over_replace {R : Type u} [CommRing R] {I : Ideal R}
    {g : DividedPowers I} {n p e : ℕ}
    {A B W : WeierstrassCurve.Affine R} [A.IsElliptic] [B.IsElliptic] [W.IsElliptic]
    {X Y : Matrix (Fin 2) (Fin 2) R} (he : A = B)
    (d : TransportDoubleSource g n B W p e X Y) : TransportDoubleSource g n A W p e X Y := by
  subst B
  exact d

theorem transport_source_over
    {K : Type u} [NormedField K] [CharZero K] [IsUltrametricDist K]
    {F : Type u} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F] (ι : F →+* K)
    {E : WeierstrassCurve.Affine (traceTransportBall K)} [E.IsElliptic]
    (D : WeierstrassCurve F) [D.IsElliptic]
    (a : AddMonoid.End D.toAffine.Point) (Q : Matrix (Fin 2) (Fin 2) F)
    (hQ : Q484.CrystalFull.LiftShortAction D a Q) :
        ∃ (_ : DecidableEq D.toAffine.FunctionField) (atlas : TraceAtlas D.toAffine)
          (u : D.toAffine.FunctionField →ₐ[F] D.toAffine.FunctionField)
          (G : Module.End F (transportH1 D)), tracePullEval atlas a u ∧ transportCohomRealizes D D u G ∧
        ∀ {RA : Type u} [CommRing RA] [Algebra RA F] (α : RA →+* traceTransportBall K)
          (A₀ : WeierstrassCurve.Affine RA) [A₀.IsElliptic]
          (ha : A₀.map α = E) (hvα : (traceTransportBall K).subtype.comp α = ι.comp (algebraMap RA F))
          (hd : D = A₀.map (algebraMap RA F)),
          let u₀ := transportPullCast hd u
          let D₀ : WeierstrassCurve F := A₀.map (algebraMap RA F)
        ∀ {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] (traceTransportBall K)]
          (W : WeierstrassCurve.Affine (traceTransportBall K)) [W.IsElliptic]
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
          (j : UA₀ →ₐ[RA] D₀.toAffine.FunctionField),
          (∀ x, j (fA₀ x) = u₀ (algebraMap D₀.toAffine.CoordinateRing D₀.toAffine.FunctionField ((traceCurveExtension A₀ F).affine x))) →
          (∀ x, j (algebraMap A₀.CoordinateRing UA₀ x) = algebraMap D₀.toAffine.CoordinateRing D₀.toAffine.FunctionField ((traceCurveExtension A₀ F).affine x)) →
          let X₀ := transportLiftMatrix (traceTransportBasis A₀).equiv (traceTransportBasis A₀).equiv
            (transportDoublePull RA A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀)
              VA₀ SA₀ UA₀ ZA₀ aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀)
          ∀ (e : ℕ) (Z : ∀ n : ℕ, Matrix (Fin 2) (Fin 2)
            (traceTransportBall K ⧸ (Ideal.span {(p:traceTransportBall K)})^(n+1))),
          (∀ n : ℕ,
            let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
            let π := Ideal.Quotient.mk J
            letI : Algebra RA (traceTransportBall K ⧸ J) := (π.comp α).toAlgebra
            TransportDoubleSource (traceTransportPadicPD p _) (n+1)
              (A₀.map (algebraMap RA (traceTransportBall K ⧸ J))) (W.map π) p e
              (X₀.map (algebraMap RA (traceTransportBall K ⧸ J))) (Z n)) →
          TransportSourceAt p e E W (Q.map ι) Z := by
  obtain ⟨inst,atlas,u,G,hg,hG,hq⟩ := hQ
  refine ⟨inst,atlas,u,G,hg,hG,?_⟩
  intro RA _ _ α A₀ _ ha hvα hd
  subst D
  intro u₀ D₀
  have hb : ι D₀.b₂ = (E.a₁:K)^2 + 4*(E.a₂:K) := by
    rw [← ha]
    have h1 := DFunLike.congr_fun hvα A₀.a₁
    have h2 := DFunLike.congr_fun hvα A₀.a₂
    change (α A₀.a₁ : K) = ι (algebraMap RA F A₀.a₁) at h1
    change (α A₀.a₂ : K) = ι (algebraMap RA F A₀.a₂) at h2
    change ι ((algebraMap RA F A₀.a₁)^2 + 4 * algebraMap RA F A₀.a₂) =
      (α A₀.a₁ : K)^2 + 4 * (α A₀.a₂ : K)
    rw [map_add,map_pow,map_mul,map_ofNat,h1,h2]
  have gauge (x : F) : (traceGauge x).map ι = traceGauge (ι x) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [traceGauge]
  have hmap : Q.map ι = traceGauge (transportShortEntry E) *
      (transportCohomMatrix D₀ D₀ G).map ι * traceGauge (-transportShortEntry E) := by
    change Q = traceGauge (-(D₀.b₂ / 12)) * transportCohomMatrix D₀ D₀ G * traceGauge (D₀.b₂ / 12) at hq
    rw [hq,Matrix.map_mul,Matrix.map_mul,gauge,gauge,map_neg,map_div₀,map_ofNat,hb]
    simp only [transportShortEntry,neg_div,neg_neg]
  intro p _ _ W _ VA₀ SA₀ UA₀ ZA₀
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ aA₀ bA₀ cA₀ dA₀ _ _ _ _ _ _ _ _ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀ j hjf hj X₀ e Z h
  refine ⟨X₀.map α,?_,?_⟩
  · have hball := transport_double_ball (S:=SA₀) A₀ aA₀ bA₀ cA₀ dA₀ habA₀ hcdA₀ fA₀ gA₀ hA₀ hfA₀ hgA₀ j u hjf hj G hG ι α hvα
    exact hmap.trans (congrArg (fun T => traceGauge (transportShortEntry E) * T *
      traceGauge (-transportShortEntry E)) hball.symm)
  · intro n π
    have he : E.map π = A₀.map (π.comp α) := by
      rw [← ha]
      exact WeierstrassCurve.map_map _ _ _
    exact transport_over_replace he (h n)
#print axioms transport_source_over
end Q484.Crystal
