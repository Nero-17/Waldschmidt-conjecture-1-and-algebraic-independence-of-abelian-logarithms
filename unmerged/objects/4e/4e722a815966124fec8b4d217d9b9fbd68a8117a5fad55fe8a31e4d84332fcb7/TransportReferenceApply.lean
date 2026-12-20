import Q484.CrystalFull.TransportReferenceSeries
import Q484.CrystalFull.TransportReferenceFromReduction
namespace Q484.Crystal
open Filter
universe u
set_option maxHeartbeats 1700000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency true
theorem transport_reference_apply
    {K : Type u} [NormedField K] [CompleteSpace K] [CharZero K] [IsUltrametricDist K]
    {O k B : Type u} [CommRing O] [CommRing k] [CommRing B] [Algebra O k] {p r : ℕ} [Fact p.Prime]
    [Algebra ℤ_[p] (traceTransportBall K)]
    (β : O →+* traceTransportBall K) (α : B →+* traceTransportBall K)
    (A : WeierstrassCurve.Affine O) [A.IsElliptic]
    (E : WeierstrassCurve.Affine k)
    (b : pdInfinityRing A) (e d : A.CoordinateRing)
    {U₁ V₁ : Type u} [CommRing U₁] [CommRing V₁]
    [Algebra E.CoordinateRing U₁] [Algebra (pdInfinityRing E) V₁]
    (wl : E.CoordinateRing →+* U₁) (wr : pdInfinityRing E →+* V₁)
    (A₀ : WeierstrassCurve.Affine B) [A₀.IsElliptic]
    (D : Matrix (Fin 2) (Fin 2) B)
    (W : WeierstrassCurve.Affine (traceTransportBall K)) [W.IsElliptic] (hw : W = A.map β)
    (Z : ∀ n : ℕ,
      let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
      {T : Matrix (Fin 2) (Fin 2) (traceTransportBall K ⧸ J) //
        TransportReferenceValue (traceTransportPadicPD p _) p (n+1) (W.map (Ideal.Quotient.mk J)) T})
    (hz : ∀ n : ℕ,
      let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
      let R := traceTransportBall K ⧸ J
      let π := Ideal.Quotient.mk J
      letI : Algebra O R := (π.comp β).toAlgebra
      let g := traceTransportPadicPD p R
      ∀ Q : Matrix (Fin 2) (Fin 2) R → Prop,
      TransportReferenceTest β π A E b e d wl wr g p (n+1) Q → Q (Z n).val)
    (hs : ∀ᶠ m : ℕ in atTop, ∀ {R : Type u} [CommRing R] (π : traceTransportBall K →+* R),
      letI : Algebra B R := (π.comp α).toAlgebra
      letI : Algebra O R := (π.comp β).toAlgebra
      ∀ (g : DividedPowers (Ideal.span {(p:R)})) (n : ℕ),
      TransportReferenceTest β π A E b e d wl wr g p n
        (TransportDoubleSource g n (A₀.map (algebraMap B R)) (A.map (algebraMap O R)) p (r*m)
          (D.map (algebraMap B R)))) :
    ∀ᶠ m : ℕ in atTop, ∀ n : ℕ,
      let J := (Ideal.span {(p:traceTransportBall K)})^(n+1)
      let π := Ideal.Quotient.mk J
      letI : Algebra B (traceTransportBall K ⧸ J) := (π.comp α).toAlgebra
      TransportDoubleSource (traceTransportPadicPD p _) (n+1)
        (A₀.map (algebraMap B (traceTransportBall K ⧸ J))) (W.map π) p (r*m)
        (D.map (algebraMap B (traceTransportBall K ⧸ J))) (Z n).val := by
  filter_upwards [hs] with m hm n
  intro J π
  letI : Algebra B (traceTransportBall K ⧸ J) := (π.comp α).toAlgebra
  letI : Algebra O (traceTransportBall K ⧸ J) := (π.comp β).toAlgebra
  have he : W.map π = A.map (algebraMap O (traceTransportBall K ⧸ J)) := by
    rw [hw]
    unfold WeierstrassCurve.Affine.map
    rw [WeierstrassCurve.map_map]
    rfl
  refine hz n (TransportDoubleSource (traceTransportPadicPD p _) (n+1)
    (A₀.map (algebraMap B (traceTransportBall K ⧸ J))) (W.map π) p (r*m)
    (D.map (algebraMap B (traceTransportBall K ⧸ J)))) ?_
  have aux (U : WeierstrassCurve.Affine (traceTransportBall K ⧸ J)) [U.IsElliptic]
      (hu : U = A.map (algebraMap O (traceTransportBall K ⧸ J))) :
      TransportReferenceTest β π A E b e d wl wr (traceTransportPadicPD p _) p (n+1)
       (TransportDoubleSource (traceTransportPadicPD p _) (n+1)
         (A₀.map (algebraMap B (traceTransportBall K ⧸ J))) U p (r*m)
         (D.map (algebraMap B (traceTransportBall K ⧸ J)))) := by
    subst U
    exact hm π _ (n+1)
  exact @aux (W.map π) _ he
#print axioms transport_reference_apply
end Q484.Crystal
