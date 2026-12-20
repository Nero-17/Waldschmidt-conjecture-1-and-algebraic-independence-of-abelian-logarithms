import Q484.HeightComplex.FrameGrid
import Q484.HeightComplex.FrameManyChart
import Q484.HeightComplex.FrameSum
import Q484.HeightComplex.FrameManySafe
import Q484.HeightComplex.TaylorProjection

namespace Q484.Height.MarkedProjection
open MvPolynomial Filter Topology Q484.FourierCut
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {I L : Type} {K : I → Type} [Field L] {d : ℕ}

def FrameForms.manyValues (A : FrameForms K d) (E : I → EllipticChart K) (p : Fin d → ℂ) :=
  manyEllipticValues E (A.x p) (fun i => A.z i p) (fun i => A.t i p) (fun i j => A.γ i j p)

def FrameForms.manyChart (A : FrameForms K d) (E : I → EllipticChart K) (p : Fin d → ℂ) :=
  affine (A.manyValues E p)

theorem frameManyGrid [Finite I] [∀ i, Finite (K i)]
    (τ : L →+* ℂ) (g₂ : I → L) (Y : ∀ i, K i → L) (a : Fin d → Frame K L)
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
        (∑ i, z i * eval (A.manyChart E (p + ∑ l, (t • z) l • symbolDirections M l))
          (MvPolynomial.map τ (frameManyW g₂ Y (a i) j))) t := by
  let path := fun c : ℂ => p + ∑ i, (c • z) i • symbolDirections M i
  have hc : ContinuousAt path 0 := by unfold path; fun_prop
  have hp : path 0 = p := by simp [path]
  have H := frameManySafeAlong (fun i => (E i).S) (fun i => (E i).X) (fun i => A.z i) (fun i => (E i).q i) p path hc hp (fun i => (E i).hd.continuous)
    (fun i => ((E i).hX _ (h₀ i)).continuousAt)
    (fun i => (A.z i).continuous_of_finiteDimensional.continuousAt) h₀ h₁ hne
  filter_upwards [H] with t h
  rw [← frameManyW_sum,funext h₂,show (fun i j => τ (Y i j)) = (fun i j => (E i).Y ((E i).q i j)) from
    funext fun i => funext (hY i)]
  refine affine_many_deriv E (frameSum (fun l => (a l).map τ) z)
    (fun c => A.x (path c)) (fun c i => A.z i (path c)) (fun c i => A.t i (path c))
    (fun c i k => A.γ i k (path c)) t
    (taylorAxisProjection M p z A.x _ hx t)
    (fun i => taylorAxisProjection M p z (A.z i) _ (hz i) t)
    (fun i => taylorAxisProjection M p z (A.t i) _ (ht i) t) ?_ h.1 h.2.1 h.2.2 j
  intro i k
  have D := taylorAxisProjection M p z (A.γ i k) _ (hg i k) t
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    mul_assoc,mul_left_comm,mul_comm] at D
  simpa only [frameSum,Frame.map,Finset.mul_sum,mul_assoc,mul_left_comm,mul_comm,path] using D

#print axioms frameManyGrid
end
end Q484.Height.MarkedProjection
