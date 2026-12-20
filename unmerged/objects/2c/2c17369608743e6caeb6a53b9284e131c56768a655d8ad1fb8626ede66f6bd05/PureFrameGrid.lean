import Q484.HeightComplex.FrameManyGrid
namespace Q484.JointCrystal
open Q484.Height.MarkedProjection MvPolynomial Filter Topology Q484.FourierCut
noncomputable section
set_option maxHeartbeats 1800000
variable {I L : Type} {K : I → Type} [Field L] {d : ℕ}

theorem pureFrameGrid [Finite I] [∀ i, Finite (K i)]
    (τ : L →+* ℂ) (g₂ : I → L) (Y : ∀ i, K i → L) (a : Fin d → Q484.Height.MarkedProjection.Frame K L)
    (A : FrameForms K d) (E : I → EllipticChart K) (M : Matrix (Fin d) (Fin d) ℂ)
    (h₂ : ∀ i, τ (g₂ i) = (E i).g₂) (hY : ∀ i j, τ (Y i j) = (E i).Y ((E i).q i j))
    (hx : ∀ l, A.x (symbolDirections M l) = τ (a l).scalar)
    (hz : ∀ i l, A.z i (symbolDirections M l) = τ ((a l).z i))
    (ht : ∀ i l, A.t i (symbolDirections M l) = τ ((a l).t i))
    (hg : ∀ i j l, A.γ i j (symbolDirections M l) =
      τ ((a l).alpha i j) - (E i).ζ ((E i).q i j) * τ ((a l).z i) + (E i).q i j * τ ((a l).t i))
    (p : Fin d → ℂ) (h₀ : ∀ i, (E i).S (A.z i p) ≠ 0)
    (h₁ : ∀ i j, (E i).S (A.z i p + (E i).q i j) ≠ 0)
    (hne : ∀ i j, (E i).X (A.z i p) - (E i).X ((E i).q i j) ≠ 0)
    (z : Fin d → ℂ) (j : Unit × P K) :
    ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun c : ℂ => A.manyChart E (p + ∑ i, (c • z) i • symbolDirections M i) j)
        (∑ i, z i * frameManyValue (fun r => τ (g₂ r)) (fun r b => τ (Y r b))
          ((a i).map τ) (A.manyChart E (p + ∑ l, (t • z) l • symbolDirections M l)) j) t := by
  simpa only [frameManyW_eval] using frameManyGrid τ g₂ Y a A E M h₂ hY hx hz ht hg p h₀ h₁ hne z j

#print axioms pureFrameGrid
end
end Q484.JointCrystal
