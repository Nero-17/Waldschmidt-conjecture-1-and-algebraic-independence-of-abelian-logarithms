import Q484.Crystal.ExceptionDeuringDenReadN7
import Q484.Crystal.ExceptionDeuringReadJointN7
namespace Q484.Crystal.NeroFirstCopy
open IsLocalRing Q484.CrystalFull WeierstrassCurve
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
set_option synthInstance.maxHeartbeats 240000

theorem firstDeuringDenChosenN7
    {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K]
    {F : Type} [Field F] [CharZero F] [DecidableEq F] [IsAlgClosed F]
    (O : ValuationSubring F) (ι : F →+* K) (α : O →+* traceTransportBall K)
    {M : IntermediateField ℚ F} (Q d : (Matrix (Fin 2) (Fin 2) M)ˣ)
    (A₀ : WeierstrassCurve.Affine O) [A₀.IsElliptic] :
    let E := A₀.map α
    let D : WeierstrassCurve F := A₀.map (algebraMap O F)
    ∀ {u : D.toAffine.FunctionField →ₐ[F] D.toAffine.FunctionField},
      firstDeuringDenUseN7 O ι α Q d A₀ u →
      ∀ {n : ℕ} {d₁ e₁ b₁ : D.toAffine.FunctionField},
        TransportReferenceIntegral ↥O (traceGenericX D.toAffine) (traceGenericY D.toAffine)
          (u (traceGenericX D.toAffine)) (u (traceGenericY D.toAffine)) d₁ e₁ b₁ n →
        ∀ (B : pdInfinityRing A₀) (e₀ d₀ : A₀.CoordinateRing)
          (i : A₀.CoordinateRing →ₐ[↥O] D.toAffine.FunctionField)
          (g : pdInfinityRing A₀ →ₐ[↥O] D.toAffine.FunctionField),
        Function.Injective i → Function.Injective g →
        g B = b₁ → i e₀ = e₁ → i d₀ = d₁ →
        i (traceFrobX A₀) = traceGenericX D.toAffine → i (traceFrobY A₀) = traceGenericY D.toAffine →
        g (traceFrobT A₀) = traceGenericX D.toAffine / traceGenericY D.toAffine →
        g (traceFrobZ A₀) = (traceGenericY D.toAffine)⁻¹ →
        IsCoprime (traceFrobZ A₀) B ∧ IsCoprime (traceFrobY A₀ * e₀) d₀ ∧
        traceTransportOverlapMap A₀ B =
          (algebraMap A₀.CoordinateRing (pdAffineIntersection A₀) e₀)^3 *
            traceTransportOverlapMap A₀ (traceFrobZ A₀)^n ∧
        ∀ (hab : IsCoprime (traceFrobZ A₀) B) (hcd : IsCoprime (traceFrobY A₀ * e₀) d₀) (result : Prop), (∀
   {VA₀ SA₀ UA₀ ZA₀ : Type} [CommRing VA₀] [CommRing SA₀]
      [CommRing UA₀] [CommRing ZA₀]
      [Algebra ↥O VA₀] [Algebra ↥O SA₀]
      [Algebra ↥O UA₀] [Algebra ↥O ZA₀]
      [Algebra A₀.CoordinateRing SA₀] [Algebra (pdInfinityRing A₀) SA₀] [Algebra VA₀ SA₀] [Algebra (pdAffineIntersection A₀) SA₀] [Algebra (pdInfinityRing A₀) VA₀]
      [IsScalarTower ↥O A₀.CoordinateRing SA₀] [IsScalarTower ↥O (pdInfinityRing A₀) SA₀] [IsScalarTower ↥O VA₀ SA₀]
      [IsScalarTower ↥O (pdAffineIntersection A₀) SA₀] [IsScalarTower ↥O (pdInfinityRing A₀) VA₀]
      [IsScalarTower A₀.CoordinateRing (pdAffineIntersection A₀) SA₀] [IsScalarTower (pdInfinityRing A₀) (pdAffineIntersection A₀) SA₀] [IsScalarTower (pdInfinityRing A₀) VA₀ SA₀]
      [Algebra VA₀ ZA₀] [Algebra A₀.CoordinateRing ZA₀] [Algebra UA₀ ZA₀] [Algebra SA₀ ZA₀] [Algebra A₀.CoordinateRing UA₀]
      [IsScalarTower ↥O VA₀ ZA₀] [IsScalarTower ↥O A₀.CoordinateRing ZA₀] [IsScalarTower ↥O UA₀ ZA₀]
      [IsScalarTower ↥O SA₀ ZA₀] [IsScalarTower ↥O A₀.CoordinateRing UA₀]
      [IsScalarTower VA₀ SA₀ ZA₀] [IsScalarTower A₀.CoordinateRing SA₀ ZA₀] [IsScalarTower A₀.CoordinateRing UA₀ ZA₀]

      [IsLocalization.Away (traceFrobZ A₀) (pdAffineIntersection A₀)] [IsLocalization.Away B VA₀]
      [IsLocalization.Away ((traceFrobZ A₀)*B) SA₀] [IsLocalization.Away (algebraMap (pdInfinityRing A₀) VA₀ (traceFrobZ A₀)) SA₀]
      [IsLocalization.Away (traceFrobY A₀ * e₀) SA₀] [IsLocalization.Away d₀ UA₀]
      [IsLocalization.Away ((traceFrobY A₀ * e₀)*d₀) ZA₀] [IsLocalization.Away (algebraMap A₀.CoordinateRing UA₀ (traceFrobY A₀ * e₀)) ZA₀]

    (fA₀ : A₀.CoordinateRing →ₐ[↥O] UA₀) (gA₀ : (pdInfinityRing A₀) →ₐ[↥O] VA₀) (hA₀ : (pdAffineIntersection A₀) →ₐ[↥O] ZA₀)
    (hfA₀ : ∀ x, hA₀ (algebraMap A₀.CoordinateRing (pdAffineIntersection A₀) x) = algebraMap UA₀ ZA₀ (fA₀ x))
    (hgA₀ : ∀ y, hA₀ (algebraMap (pdInfinityRing A₀) (pdAffineIntersection A₀) y) = algebraMap VA₀ ZA₀ (gA₀ y))
          (j : UA₀ →ₐ[↥O] D.toAffine.FunctionField), Function.Injective j →
          (∀ x, j (fA₀ x) = u (algebraMap D.toAffine.CoordinateRing D.toAffine.FunctionField ((traceCurveExtension A₀ F).affine x))) →
          (∀ x, j (algebraMap A₀.CoordinateRing UA₀ x) = algebraMap D.toAffine.CoordinateRing D.toAffine.FunctionField ((traceCurveExtension A₀ F).affine x)) →
          let X₀ := transportLiftMatrix (traceTransportBasis A₀).equiv (traceTransportBasis A₀).equiv
            (transportDoublePull ↥O A₀.CoordinateRing (pdInfinityRing A₀) (pdAffineIntersection A₀)
              VA₀ SA₀ UA₀ ZA₀ (traceFrobZ A₀) B (traceFrobY A₀ * e₀) d₀ hab hcd fA₀ gA₀ hA₀ hfA₀ hgA₀)
          traceGauge (transportShortEntry E) * (X₀.map α).map (traceTransportBall K).subtype *
            traceGauge (-transportShortEntry E) = ((d * Q * d⁻¹).val.map M.val).map ι → result) → result := by
  intro E D u read n d₁ e₁ b₁ given B e₀ d₀ i g hi hg hB he hd hx hy ht hz
  unfold firstDeuringDenUseN7 at read
  dsimp only at read
  obtain ⟨B',e',d',i',g',hb',he',hd',hx',hy',ht',hz',realized⟩ :=
    read (n:=n) (d₁:=d₁) (e₁:=e₁) (b₁:=b₁) given
  obtain ⟨eqB,eqE,eqD⟩ := firstDeuringDenUniqueN7 A₀
    (i:=i') (i':=i) (g:=g') (g':=g) (B:=B') (B':=B)
    (E:=e') (E':=e₀) (D:=d') (D':=d₀) hi hg
    (hx'.trans hx.symm) (hy'.trans hy.symm) (ht'.trans ht.symm) (hz'.trans hz.symm)
    (hb'.trans hB.symm) (he'.trans he.symm) (hd'.trans hd.symm)
  subst B'
  subst e'
  subst d'
  exact realized

#print axioms firstDeuringDenChosenN7
end Q484.Crystal.NeroFirstCopy
