import Q484.CrystalFull.TransportLiftSquareFrob
import Q484.Crystal.TraceTransportFrobAll
namespace Q484.Crystal
open MvPolynomial
universe u
variable {R U X : Type u} [CommRing R] [CommRing U] [CommRing X]
  [Algebra R U] [Algebra R X] {I : Ideal R} {g : DividedPowers I}
  {A W : WeierstrassCurve.Affine R}
set_option maxHeartbeats 2700000

theorem transport_frob_left {p r n : ℕ} [Fact p.Prime] (hp : (p:R) ∈ I)
    (m : R) (hm : I = Ideal.span {m}) (hn : (p:R)^n = 0)
    (P : TraceFrobAction g (p^n) A W (p^r))
    [Algebra W.CoordinateRing U] [Algebra A.CoordinateRing X]
    [IsScalarTower R W.CoordinateRing U] [IsScalarTower R A.CoordinateRing X]
    (d : A.CoordinateRing) (e : W.CoordinateRing) [IsLocalization.Away d X] [IsLocalization.Away e U]
    (D E : MvPolynomial (Fin 2) R)
    (h : ∀ j, E.coeff j - (D.coeff j)^(p^r) ∈ I)
    (hd : eval₂ (algebraMap R A.CoordinateRing) ![traceFrobX A,traceFrobY A] D = d)
    (he : eval₂ (algebraMap R W.CoordinateRing) ![traceFrobX W,traceFrobY W] E = e) :
    ∃ F : U →ₐ[R] X, (∀ z, F (algebraMap W.CoordinateRing U z) =
      algebraMap A.CoordinateRing X (P.cover.left.f P.start z)) ∧
      let π := Ideal.Quotient.mk (I.map (algebraMap R X))
      π (F (algebraMap W.CoordinateRing U (traceFrobX W))) = π ((algebraMap A.CoordinateRing X (traceFrobX A))^(p^r)) ∧
      π (F (algebraMap W.CoordinateRing U (traceFrobY W))) = π ((algebraMap A.CoordinateRing X (traceFrobY A))^(p^r)) := by
  obtain ⟨t,_⟩ := principalPD_exists g m hm (algebraMap R X) rfl
  have nil := (trace_transport_pd_level X (Fact.out : p.Prime) hn t).2
  have hcoord : ∀ i : Fin 2, P.cover.left.f P.start (![traceFrobX W,traceFrobY W] i) -
      (![traceFrobX A,traceFrobY A] i)^(p^r) ∈ I.map (algebraMap R A.CoordinateRing) := by
    intro i
    apply Ideal.Quotient.eq.mp
    fin_cases i
    · exact (congrArg (Ideal.Quotient.mk _) (P.affine P.start).1).trans P.start.property.2.1
    · exact (congrArg (Ideal.Quotient.mk _) (P.affine P.start).2).trans P.start.property.2.2
  obtain ⟨F,u,v⟩ := transport_frob_local (U:=U) (r:=r) I hp nil (P.cover.left.f P.start)
    ![traceFrobX A,traceFrobY A] ![traceFrobX W,traceFrobY W] hcoord d e D E h hd he
  exact ⟨F,u,v 0,v 1⟩
#print axioms transport_frob_left

theorem transport_frob_right {p r n : ℕ} [Fact p.Prime] (hp : (p:R) ∈ I)
    (m : R) (hm : I = Ideal.span {m}) (hn : (p:R)^n = 0)
    (P : TraceFrobAction g (p^n) A W (p^r))
    [Algebra (pdInfinityRing W) U] [Algebra (pdInfinityRing A) X]
    [IsScalarTower R (pdInfinityRing W) U] [IsScalarTower R (pdInfinityRing A) X]
    (d : (pdInfinityRing A)) (e : (pdInfinityRing W)) [IsLocalization.Away d X] [IsLocalization.Away e U]
    (D E : MvPolynomial (Fin 2) R)
    (h : ∀ j, E.coeff j - (D.coeff j)^(p^r) ∈ I)
    (hd : eval₂ (algebraMap R (pdInfinityRing A)) ![traceFrobT A,traceFrobZ A] D = d)
    (he : eval₂ (algebraMap R (pdInfinityRing W)) ![traceFrobT W,traceFrobZ W] E = e) :
    ∃ F : U →ₐ[R] X, (∀ z, F (algebraMap (pdInfinityRing W) U z) =
      algebraMap (pdInfinityRing A) X (P.cover.right.f P.stop z)) ∧
      let π := Ideal.Quotient.mk (I.map (algebraMap R X))
      π (F (algebraMap (pdInfinityRing W) U (traceFrobT W))) = π ((algebraMap (pdInfinityRing A) X (traceFrobT A))^(p^r)) ∧
      π (F (algebraMap (pdInfinityRing W) U (traceFrobZ W))) = π ((algebraMap (pdInfinityRing A) X (traceFrobZ A))^(p^r)) := by
  obtain ⟨t,_⟩ := principalPD_exists g m hm (algebraMap R X) rfl
  have nil := (trace_transport_pd_level X (Fact.out : p.Prime) hn t).2
  have hcoord : ∀ i : Fin 2, P.cover.right.f P.stop (![traceFrobT W,traceFrobZ W] i) -
      (![traceFrobT A,traceFrobZ A] i)^(p^r) ∈ I.map (algebraMap R (pdInfinityRing A)) := by
    intro i
    apply Ideal.Quotient.eq.mp
    fin_cases i
    · exact (congrArg (Ideal.Quotient.mk _) (P.infinity P.stop).1).trans P.stop.property.2.1
    · exact (congrArg (Ideal.Quotient.mk _) (P.infinity P.stop).2).trans P.stop.property.2.2
  obtain ⟨F,u,v⟩ := transport_frob_local (U:=U) (r:=r) I hp nil (P.cover.right.f P.stop)
    ![traceFrobT A,traceFrobZ A] ![traceFrobT W,traceFrobZ W] hcoord d e D E h hd he
  exact ⟨F,u,v 0,v 1⟩
#print axioms transport_frob_right

end Q484.Crystal
