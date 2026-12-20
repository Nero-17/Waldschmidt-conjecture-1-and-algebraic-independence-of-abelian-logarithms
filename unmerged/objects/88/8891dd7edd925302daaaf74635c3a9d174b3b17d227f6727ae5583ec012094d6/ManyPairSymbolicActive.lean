import Q484.JointCrystal.PureFrameActive
import Q484.JointCrystal.ManyPairSymbolicJet
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.HeightFull Q484.FourierCut MvPolynomial
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {I L F U : Type} {K : I → Type} [Fintype I] [∀ i, Fintype (K i)]
    [Field L] [Field F] [Algebra L F] {d : ℕ}

theorem manyPairSymbolicActive {G T : Type} (τ : F →+* ℂ) (g₂ : I → L) (Y : ∀ i, K i → L) (a : Fin d → Frame K L)
    (A : FrameForms K d) (E : I → EllipticChart K) (M : Matrix (Fin d) (Fin d) ℂ)
    (h₂ : ∀ i, τ (algebraMap L F (g₂ i)) = (E i).g₂)
    (hY : ∀ i j, τ (algebraMap L F (Y i j)) = (E i).Y ((E i).q i j))
    (hx : ∀ l, A.x (symbolDirections M l) = τ (algebraMap L F (a l).scalar))
    (hz : ∀ i l, A.z i (symbolDirections M l) = τ (algebraMap L F ((a l).z i)))
    (ht : ∀ i l, A.t i (symbolDirections M l) = τ (algebraMap L F ((a l).t i)))
    (hg : ∀ i j l, A.γ i j (symbolDirections M l) =
      τ (algebraMap L F ((a l).alpha i j)) - (E i).ζ ((E i).q i j) * τ (algebraMap L F ((a l).z i)) +
        (E i).q i j * τ (algebraMap L F ((a l).t i)))
    (grid : G → Fin d → ℝ) (π : Equiv.Perm G)
    (ok : G → Prop) (V : G → Values (F:=F) K)
    {Ω : Set (Fin d → ℝ)} {η radius B : ℝ} (hη : 0 < η) (hr : 0 ≤ radius)
    (hb : generatorBalls (A.manyChart E) Ω η radius B)
    (hv : ∀ y, ok y → 3 * η ≤ Metric.infDist (grid (π y)) Ωᶜ →
      GridManyValues τ (V y) A E (fun j => (grid (π y) j : ℂ)))
    (q : U → MvPolynomial (Unit × P K) L)
    (W : Fin d → Unit × P K → MvPolynomial (Unit × P K) (MvPolynomial T F))
    (z : T → F)
    (hw : ∀ i j, MvPolynomial.map (eval z) (W i j) =
      MvPolynomial.map (algebraMap L F) (frameManyW g₂ Y (a i) j)) :
    let a₁ := fun u y => manyPairSymbolicJet (denom K) W q
      (point (ok y) (V y)) u
    ∀ u y, ok y → 3 * η ≤ Metric.infDist (grid (π y)) Ωᶜ → ∀ k : Fin d → ℕ,
      τ (eval z (a₁ u y k)) =
        holoMultiDeriv (symbolDirections M) k
          (conjugatePolynomial τ (MvPolynomial.map (algebraMap L F) (q u)) (A.manyChart E))
          (fun j => (grid (π y) j : ℂ)) / ∏ j, ((k j).factorial : ℂ) := by
  intro a₁ u y hy hdist k
  dsimp only [a₁]
  rw [manyPairSymbolicJet_eval _ _ _ _ z _ hw]
  exact pureFrameActive τ g₂ Y a A E M h₂ hY hx hz ht hg grid π ok V hη hr hb hv q u y hy hdist k

#print axioms manyPairSymbolicActive
end Q484.JointCrystal
