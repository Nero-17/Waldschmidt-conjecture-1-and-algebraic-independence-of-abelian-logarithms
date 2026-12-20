import Q484.CrystalFull.TransportTorsorXY22
import Q484.CrystalFull.TransportArrowCompositeBoundary20
namespace Q484.CrystalFull
open Q484.Crystal
universe u
set_option maxHeartbeats 4600000

theorem torsorFrobCompare22 {R T X Y : Type u} [CommRing R] [CommRing T] [CommRing X] [CommRing Y]
    [Algebra R T] [Algebra R X] [Algebra R Y] [Algebra X T] [Algebra Y T]
    [IsScalarTower R X T] [IsScalarTower R Y T]
    (W A : WeierstrassCurve.Affine R) [W.IsElliptic] [A.IsElliptic]
    {I : Ideal R} {g : DividedPowers I} {N q : ℕ} {C D J : Type u}
    (P : TraceFrobAction g N A W q)
    (Q : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) X Y T C D J)
    (hq : Q.realized g N) (ρ : pdAffineIntersection A →ₐ[R] T) (k : C) (l : D)
    (xy : let π := Ideal.Quotient.mk (I.map (algebraMap R T))
          let α := ρ.comp (IsScalarTower.toAlgHom R A.CoordinateRing (pdAffineIntersection A))
          π (algebraMap X T (Q.left.f k (traceFrobX W))) = π ((α (traceFrobX A))^q) ∧
          π (algebraMap X T (Q.left.f k (traceFrobY W))) = π ((α (traceFrobY A))^q)) :
    ∃ (M : Ideal T) (e : DividedPowers M) (pos : 0 < N) (ht : (N : T) = 0)
      (F : TracePathAtlas R T (pdAffineIntersection W) M N (ULift.{u} (Fin 4))),
      M = I.map (algebraMap R T) ∧ g.IsDPMorphism e (algebraMap R T) ∧
      F.f ⟨0⟩ = ρ.comp (P.cover.both.f (P.cover.l P.start)) ∧ F.f ⟨1⟩ = ρ.comp (P.cover.both.f (P.cover.r P.stop)) ∧
      F.f ⟨2⟩ = Q.both.f (Q.l k) ∧ F.f ⟨3⟩ = Q.both.f (Q.r l) ∧
      ∀ v : R × R, let z := ((traceTransportBasis W).vector v).val
                   let η := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) z.1.1
                   let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
                   (Q.oneMap k l z).2 - ρ (P.cover.oneMap P.start P.stop z).2 =
                     F.integral e pos ht ⟨0⟩ ⟨2⟩ η - F.integral e pos ht ⟨1⟩ ⟨3⟩ ω := by
  apply torsorRealizedXY22 W P.cover Q P.real hq ρ P.start P.stop k l
  let α := ρ.comp (IsScalarTower.toAlgHom R A.CoordinateRing (pdAffineIntersection A))
  let π := Ideal.Quotient.mk (I.map (algebraMap R T))
  have side (z : W.CoordinateRing) :
      π (ρ (P.cover.both.f (P.cover.r P.stop) (algebraMap W.CoordinateRing (pdAffineIntersection W) z))) =
        π (α (P.cover.left.f P.start z)) := by
    obtain ⟨K,d,pos,hs,hK,_,⟨H⟩⟩ := P.real.2.2
    let a := P.cover.l P.start
    let b := P.cover.r P.stop
    let w := algebraMap W.CoordinateRing (pdAffineIntersection W) z
    have diff : P.cover.both.f b w - P.cover.both.f a w ∈ K := by
      rw [H.ef,← H.atlas.target a b,← H.atlas.target a a]
      exact trace_path_eval_diff _ _ (H.atlas.zero a) (H.atlas.mem a b) _
    rw [hK] at diff
    have same := trace_transport_frob_compose_power I 1 0 1 ρ (ρ (P.cover.both.f a w))
      (P.cover.both.f a w) (P.cover.both.f b w) (by simp) (by simpa using Ideal.Quotient.eq.mpr diff)
    simp only [pow_one,one_pow] at same
    refine same.trans ?_
    unfold a w
    rw [P.cover.lf]
    rfl
  have push {x y : A.CoordinateRing} (h : Ideal.Quotient.mk (I.map (algebraMap R A.CoordinateRing)) y =
      Ideal.Quotient.mk (I.map (algebraMap R A.CoordinateRing)) (x^q)) :
      π (α y) = π ((α x)^q) := by
    simpa only [pow_zero,pow_one,zero_add] using
      trace_transport_frob_compose_power I q 0 1 α (α x) x y (by simp) (by simpa using h)
  constructor
  · apply Ideal.Quotient.eq.mp
    rw [Q.lf,side,(P.affine P.start).1]
    exact (push P.start.property.2.1).trans xy.1.symm
  · apply Ideal.Quotient.eq.mp
    rw [Q.lf,side,(P.affine P.start).2]
    exact (push P.start.property.2.2).trans xy.2.symm
#print axioms torsorFrobCompare22
end Q484.CrystalFull
