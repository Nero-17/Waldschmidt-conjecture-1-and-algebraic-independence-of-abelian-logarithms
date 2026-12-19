import Q484.HeightComplex.FrameChart
import Q484.HeightComplex.FrameSum
import Q484.HeightComplex.FrameSafe
import Q484.HeightComplex.TaylorProjection

namespace Q484.Height.MarkedProjection
open MvPolynomial Filter Topology Q484.FourierCut
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable {I L : Type} {K : I → Type} [Field L] {d : ℕ}

structure FrameForms (K : I → Type) (d : ℕ) where
  x : (Fin d → ℂ) →ₗ[ℂ] ℂ
  z : I → (Fin d → ℂ) →ₗ[ℂ] ℂ
  t : I → (Fin d → ℂ) →ₗ[ℂ] ℂ
  γ : ∀ i, K i → (Fin d → ℂ) →ₗ[ℂ] ℂ

def FrameForms.values (A : FrameForms K d) (E : EllipticChart K) (p : Fin d → ℂ) :=
  E.values (A.x p) (fun i => A.z i p) (fun i => A.t i p) (fun i j => A.γ i j p)

def FrameForms.chart (A : FrameForms K d) (E : EllipticChart K) (p : Fin d → ℂ) :=
  affine (A.values E p)

theorem frameGrid [Finite I] [∀ i, Finite (K i)]
    (τ : L →+* ℂ) (g₂ : L) (Y : ∀ i, K i → L) (a : Fin d → Frame K L)
    (A : FrameForms K d) (E : EllipticChart K) (M : Matrix (Fin d) (Fin d) ℂ)
    (h₂ : τ g₂ = E.g₂) (hY : ∀ i j, τ (Y i j) = E.Y (E.q i j))
    (hx : ∀ l, A.x (symbolDirections M l) = τ (a l).scalar)
    (hz : ∀ i l, A.z i (symbolDirections M l) = τ ((a l).z i))
    (ht : ∀ i l, A.t i (symbolDirections M l) = τ ((a l).t i))
    (hg : ∀ i j l, A.γ i j (symbolDirections M l) =
      τ ((a l).alpha i j) - E.ζ (E.q i j) * τ ((a l).z i) + E.q i j * τ ((a l).t i))
    (p : Fin d → ℂ) (h₀ : ∀ i, E.S (A.z i p) ≠ 0)
    (h₁ : ∀ i j, E.S (A.z i p + E.q i j) ≠ 0)
    (hne : ∀ i j, E.X (A.z i p) - E.X (E.q i j) ≠ 0)
    (z : Fin d → ℂ) (j : Unit × P K) :
    ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun c : ℂ => A.chart E (p + ∑ i, (c • z) i • symbolDirections M i) j)
        (∑ i, z i * eval (A.chart E (p + ∑ l, (t • z) l • symbolDirections M l))
          (MvPolynomial.map τ (frameW g₂ Y (a i) j))) t := by
  let path := fun c : ℂ => p + ∑ i, (c • z) i • symbolDirections M i
  have hc : ContinuousAt path 0 := by unfold path; fun_prop
  have hp : path 0 = p := by simp [path]
  have H := frameSafeAlong E.S E.X (fun i => A.z i) E.q p path hc hp E.hd.continuous
    (fun i => (E.hX _ (h₀ i)).continuousAt)
    (fun i => (A.z i).continuous_of_finiteDimensional.continuousAt) h₀ h₁ hne
  filter_upwards [H] with t h
  rw [← frameW_sum,h₂,show (fun i j => τ (Y i j)) = (fun i j => E.Y (E.q i j)) from
    funext fun i => funext (hY i)]
  refine affine_deriv E (frameSum (fun l => (a l).map τ) z)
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

#print axioms frameGrid
end
end Q484.Height.MarkedProjection
