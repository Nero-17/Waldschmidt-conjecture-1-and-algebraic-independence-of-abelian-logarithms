import Q484.HeightComplex.PointManyGrid
import Q484.HeightComplex.JetAtChart
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {I L F U : Type} {K : I → Type} [Fintype I] [∀ i, Fintype (K i)]
    [Field L] [Field F] [Algebra L F] {d : ℕ}

theorem pureFrameJet (τ : F →+* ℂ) (g₂ : I → L) (Y : ∀ i, K i → L) (a : Fin d → Frame K L)
    (A : FrameForms K d) (E : I → EllipticChart K) (M : Matrix (Fin d) (Fin d) ℂ)
    (h₂ : ∀ i, τ (algebraMap L F (g₂ i)) = (E i).g₂)
    (hY : ∀ i j, τ (algebraMap L F (Y i j)) = (E i).Y ((E i).q i j))
    (hx : ∀ l, A.x (symbolDirections M l) = τ (algebraMap L F (a l).scalar))
    (hz : ∀ i l, A.z i (symbolDirections M l) = τ (algebraMap L F ((a l).z i)))
    (ht : ∀ i l, A.t i (symbolDirections M l) = τ (algebraMap L F ((a l).t i)))
    (hg : ∀ i j l, A.γ i j (symbolDirections M l) =
      τ (algebraMap L F ((a l).alpha i j)) - (E i).ζ ((E i).q i j) * τ (algebraMap L F ((a l).z i)) +
        (E i).q i j * τ (algebraMap L F ((a l).t i)))
    (p : Fin d → ℂ) (ok : Prop) (hok : ok) (V : Values (F:=F) K)
    (hv : GridManyValues τ V A E p)
    (ha : ∀ j, AnalyticAt ℂ (fun y => A.manyChart E y j) p)
    (q : U → MvPolynomial (Unit × P K) L) (u : U) (k : Fin d → ℕ) :
    τ (jetAtPoint (denom K) (fun i => frameManyW g₂ Y (a i)) q (point ok V) u k) =
      holoMultiDeriv (symbolDirections M) k
        (conjugatePolynomial (τ.comp (algebraMap L F)) (q u) (A.manyChart E)) p /
        ∏ j, ((k j).factorial : ℂ) := by
  have hp := (valid ok V).mpr hok
  exact jetAtChart τ (denom K) (fun i => frameManyW g₂ Y (a i)) q (point ok V) hp
    (A.manyChart E) (symbolDirections M) p
    (affine_map τ V (A.manyValues E p) hp hv.scalar hv.second hv.wp hv.wp' hv.mark hv.torus) ha
    (frameManyGrid (τ.comp (algebraMap L F)) g₂ Y a A E M h₂ hY hx hz ht hg p
      hv.regular hv.plus hv.separated) u k

#print axioms pureFrameJet
end Q484.JointCrystal
