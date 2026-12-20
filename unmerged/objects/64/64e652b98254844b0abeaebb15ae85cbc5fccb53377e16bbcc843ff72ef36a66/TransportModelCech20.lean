import Q484.CrystalFull.TransportModelEnvelope20
import Q484.CrystalFull.TransportFreeEnvelopeCech20
namespace Q484.CrystalFull
open Q484.Crystal Polynomial KaehlerDifferential
universe u
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
variable {R : Type u} [CommRing R] {D₀ : Ideal R}


theorem pdModelCech20 (g : DividedPowers D₀) (W : WeierstrassCurve.Affine R) [W.IsElliptic] :
    ∃ (D : Type u) (_ : CommRing D) (_ : Algebra R D)
      (J : Ideal D) (e : DividedPowers J) (a b : pdAffineIntersection W →ₐ[R] D),
    g.IsDPMorphism e (algebraMap R D) ∧ (∀ t, a t - b t ∈ J) ∧
    (∀ (S : Type u) [CommRing S] [Algebra R S] (M : Ideal S) (h : DividedPowers M),
      g.IsDPMorphism h (algebraMap R S) → ∀ l q : pdAffineIntersection W →ₐ[R] S,
      (∀ t, l t - q t ∈ M) →
        ∃! f : D →ₐ[R] S, e.IsDPMorphism h f.toRingHom ∧ f.comp a = l ∧ f.comp b = q) ∧
    ∀ {N q : ℕ} {A : WeierstrassCurve.Affine R} [A.IsElliptic]
      (P : TraceFrobAction g N A W q) (v w : R × R)
      (t : D) (η : Ω[pdAffineIntersection W⁄R]),
    (let z := ((traceTransportBasis W).vector v).val
         let i := P.cover.l P.start
         let j := P.cover.r P.stop
         let ω := KaehlerDifferential.map R R (pdInfinityRing W) (pdAffineIntersection W) z.1.2
         KaehlerDifferential.D R D t + freeFormPull b ω - freeFormPull a η ∈ freePDRelations R e ∧
         ∀ (K : Ideal (pdAffineIntersection A)) (d : DividedPowers K),
           K = D₀.map (algebraMap R (pdAffineIntersection A)) →
           g.IsDPMorphism d (algebraMap R (pdAffineIntersection A)) →
           ∃ x y : D →ₐ[R] pdAffineIntersection A,
             e.IsDPMorphism d x.toRingHom ∧ e.IsDPMorphism d y.toRingHom ∧
             x.comp a = P.cover.both.f i ∧ x.comp b = P.cover.both.f i ∧
             y.comp a = P.cover.both.f i ∧ y.comp b = P.cover.both.f j ∧
             x t = P.cover.both.f i z.2 ∧
             ∃ closed : kahlerTotalNext R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A)
               ((P.cover.left.pull P.start z.1.1,P.cover.right.pull P.stop z.1.2),y t) = 0,
             (curveCechForms R A.CoordinateRing (pdInfinityRing A) (pdAffineIntersection A)).symm
               (Submodule.Quotient.mk ⟨((P.cover.left.pull P.start z.1.1,
                 P.cover.right.pull P.stop z.1.2),y t),closed⟩) = (traceTransportBasis A).equiv w) →
    standardAugmentedRead P v w := by
  obtain ⟨D,hD,hA,J,e,a,b,base,ab,env⟩ := pdDiagonalEnvelope20 g (pdAffineIntersection W)
  letI := hD
  letI := hA
  refine ⟨D,hD,hA,J,e,a,b,base,ab,env,?_⟩
  intro N q A hE P v w t η h
  exact freeEnvelopeCech20 P v w e a b env ab t η h
#print axioms pdModelCech20
end Q484.CrystalFull
