import Q484.HeightComplex.FrameManyDerivation
import Q484.HeightComplex.FrameChart
import Q484.HeightComplex.PrincipalDirection

namespace Q484.Height.MarkedProjection
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
variable {I : Type} {K : I → Type}

def manyEllipticValues (E : I → EllipticChart K) (x : ℂ) (z t : I → ℂ)
    (γ : ∀ i, K i → ℂ) : Values (F := ℂ) K :=
  ⟨x,fun i => t i - (E i).ζ (z i),fun i => (E i).X (z i),fun i => (E i).Y (z i),
    fun i j => (E i).X ((E i).q i j),fun i j => Complex.exp (γ i j) *
      ((E i).s i j * (E i).S (z i + (E i).q i j) / ((E i).S (z i) * (E i).S ((E i).q i j)) *
        Complex.exp (-(t i * (E i).q i j)))⟩

theorem affine_many_deriv (E : I → EllipticChart K) (a : Frame K ℂ)
    (x : ℂ → ℂ) (z t : ℂ → I → ℂ) (γ : ℂ → ∀ i, K i → ℂ) (u : ℂ)
    (hx : HasDerivAt x a.scalar u)
    (hz : ∀ i, HasDerivAt (fun c => z c i) (a.z i) u)
    (ht : ∀ i, HasDerivAt (fun c => t c i) (a.t i) u)
    (hg : ∀ i j, HasDerivAt (fun c => γ c i j)
      (a.alpha i j - (E i).ζ ((E i).q i j) * a.z i + (E i).q i j * a.t i) u)
    (h₀ : ∀ i, (E i).S (z u i) ≠ 0)
    (h₁ : ∀ i j, (E i).S (z u i + (E i).q i j) ≠ 0)
    (hne : ∀ i j, (E i).X (z u i) - (E i).X ((E i).q i j) ≠ 0)
    (j : Unit × P K) :
    let v := fun c => affine (manyEllipticValues E (x c) (z c) (t c) (γ c))
    HasDerivAt (fun c => v c j)
      (frameManyValue (fun i => (E i).g₂) (fun i k => (E i).Y ((E i).q i k)) a (v u) j) u := by
  intro v
  rcases j with ⟨_,_|(_|⟨i,r⟩|⟨⟨i,j⟩,r⟩)⟩
  · exact hasDerivAt_const u (1 : ℂ)
  · exact hx
  · obtain ⟨hX,hY,hb⟩ := principalXYZ (hz i) (ht i) ((E i).hX _ (h₀ i)) ((E i).hY _ (h₀ i))
      ((E i).hζ _ (h₀ i))
    fin_cases r
    · exact hb
    · exact hX
    · exact hY
  · have H := principalNode (hz i) (ht i) (hg i j) ((E i).hX _ (h₀ i)) ((E i).hY _ (h₀ i))
      ((E i).hζ _ (h₀ i)) (hne i j) (E i).hd ((E i).hs i j) ((E i).hq i j) (h₀ i) (h₁ i j)
      (E i).hlog ((E i).hadd _ i j (h₀ i) (h₁ i j) (hne i j))
    dsimp only at H
    rw [show a.alpha i j - (E i).ζ ((E i).q i j) * a.z i + (E i).q i j * a.t i +
      (E i).ζ ((E i).q i j) * a.z i - (E i).q i j * a.t i = a.alpha i j by ring] at H
    fin_cases r
    · exact H.2.2.2.1
    · exact H.2.2.2.2.1
    · exact H.2.2.2.2.2


#print axioms affine_many_deriv
end
end Q484.Height.MarkedProjection
