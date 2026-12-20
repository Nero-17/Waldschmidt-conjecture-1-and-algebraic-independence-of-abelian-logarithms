import Q484.CrystalFull.TransportPowerKillFinite
namespace Q484.Crystal
universe u
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1400000

private theorem transport_double_reindex {R : Type u} [CommRing R] {I : Ideal R}
    {g : DividedPowers I} {N q : ℕ}
    {A W B D : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic] [B.IsElliptic] [D.IsElliptic]
    {X Y : Matrix (Fin 2) (Fin 2) R}
    (ha : A = B) (hw : W = D)
    (h : ∀ P : TraceFrobAction g N B D q, TransportLiftDiagram P X Y) :
    ∀ P : TraceFrobAction g N A W q, TransportLiftDiagram P X Y := by
  subst B D
  exact h

theorem transport_double_reduced
    {R RA RW : Type u} [CommRing R] [CommRing RA] [CommRing RW]
    (a : RA →+* R) (w : RW →+* R)
    (A₀ : WeierstrassCurve.Affine RA) (W₀ : WeierstrassCurve.Affine RW)
    [A₀.IsElliptic] [W₀.IsElliptic]
    (X₀ : Matrix (Fin 2) (Fin 2) RA) (Y₀ : Matrix (Fin 2) (Fin 2) RW)
    {A W : WeierstrassCurve.Affine R} [A.IsElliptic] [W.IsElliptic]
    {X Y : Matrix (Fin 2) (Fin 2) R}
    (ha : A₀.map a = A) (hw : W₀.map w = W)
    (hx : X₀.map a = X) (hy : Y₀.map w = Y)
    {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] (n q : ℕ)
    (h : let J := (Ideal.span {(p:R)})^(n+1)
         letI : Algebra RA (R ⧸ J) := ((Ideal.Quotient.mk J).comp a).toAlgebra
         letI : Algebra RW (R ⧸ J) := ((Ideal.Quotient.mk J).comp w).toAlgebra
         ∀ P : TraceFrobAction (traceTransportPadicPD p (R ⧸ J)) (p^(n+1))
           (A₀.map (algebraMap RA (R ⧸ J))) (W₀.map (algebraMap RW (R ⧸ J))) q,
         TransportLiftDiagram P (X₀.map (algebraMap RA (R ⧸ J))) (Y₀.map (algebraMap RW (R ⧸ J)))) :
    let π := Ideal.Quotient.mk ((Ideal.span {(p:R)})^(n+1))
    ∀ P : TraceFrobAction (traceTransportPadicPD p _) (p^(n+1)) (A.map π) (W.map π) q,
      TransportLiftDiagram P (X.map π) (Y.map π) := by
  subst A W X Y
  intro π
  refine transport_double_reindex (B:=A₀.map (π.comp a)) (D:=W₀.map (π.comp w)) ?_ ?_ h
  · exact WeierstrassCurve.map_map _ _ _
  · exact WeierstrassCurve.map_map _ _ _

#print axioms transport_double_reduced
end Q484.Crystal
