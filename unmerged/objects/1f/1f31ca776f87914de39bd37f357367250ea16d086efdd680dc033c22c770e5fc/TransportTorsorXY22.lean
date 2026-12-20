import Q484.CrystalFull.TransportTorsorRealized22
import Q484.CrystalFull.TransportTorsorLiftOverlap22
import Q484.CrystalFull.TransportArrowOneReal20
namespace Q484.CrystalFull
open Q484.Crystal
universe u
set_option maxHeartbeats 2200000

theorem torsorRealizedXY22 {R S T U V X Y : Type u}
    [CommRing R] [CommRing S] [CommRing T] [CommRing U] [CommRing V] [CommRing X] [CommRing Y]
    [Algebra R S] [Algebra R T] [Algebra R U] [Algebra R V] [Algebra R X] [Algebra R Y]
    [Algebra U S] [Algebra V S] [Algebra X T] [Algebra Y T]
    [IsScalarTower R U S] [IsScalarTower R V S] [IsScalarTower R X T] [IsScalarTower R Y T]
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] {I : Ideal R} {g : DividedPowers I} {N : ℕ}
    {A B C D L J : Type u}
    (P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) U V S A B L)
    (Q : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) X Y T C D J)
    (hp : P.realized g N) (hq : Q.realized g N)
    (ρ : S →ₐ[R] T) (i : A) (j : B) (k : C) (l : D)
    (xy : let m := algebraMap W.CoordinateRing (pdAffineIntersection W)
          let x := m (AdjoinRoot.of W.polynomial Polynomial.X)
          let y := m (AdjoinRoot.root W.polynomial)
          ρ (P.both.f (P.r j) x) - Q.both.f (Q.l k) x ∈ I.map (algebraMap R T) ∧
          ρ (P.both.f (P.r j) y) - Q.both.f (Q.l k) y ∈ I.map (algebraMap R T)) :
    ∃ (M : Ideal T) (e : DividedPowers M) (pos : 0 < N) (ht : (N : T) = 0)
      (F : TracePathAtlas R T (pdAffineIntersection W) M N (ULift.{u} (Fin 4))),
      M = I.map (algebraMap R T) ∧ g.IsDPMorphism e (algebraMap R T) ∧
      F.f ⟨0⟩ = ρ.comp (P.both.f (P.l i)) ∧ F.f ⟨1⟩ = ρ.comp (P.both.f (P.r j)) ∧
      F.f ⟨2⟩ = Q.both.f (Q.l k) ∧ F.f ⟨3⟩ = Q.both.f (Q.r l) ∧
      ∀ v : R × R, let z := ((traceTransportBasis W).vector v).val
                   let η := KaehlerDifferential.map R R W.CoordinateRing (pdAffineIntersection W) z.1.1
                   let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
                   (Q.oneMap k l z).2 - ρ (P.oneMap i j z).2 =
                     F.integral e pos ht ⟨0⟩ ⟨2⟩ η - F.integral e pos ht ⟨1⟩ ⟨3⟩ ω := by
  apply torsorRealizedCompare22 W P Q hp hq ρ i j k l
  let m := Ideal.Quotient.mkₐ R (I.map (algebraMap R T))
  have eq : m.comp (ρ.comp (P.both.f (P.r j))) = m.comp (Q.both.f (Q.l k)) := by
    apply IsLocalization.algHom_ext (Submonoid.powers (AdjoinRoot.root W.polynomial))
    exact trace_transport_u_ext W _ _ (Ideal.Quotient.eq.mpr xy.1) (Ideal.Quotient.eq.mpr xy.2)
  intro x
  exact Ideal.Quotient.eq.mp (DFunLike.congr_fun eq x)
#print axioms torsorRealizedXY22
end Q484.CrystalFull
