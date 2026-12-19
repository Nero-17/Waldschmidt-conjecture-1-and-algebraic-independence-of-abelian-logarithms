import Q484.SingleCrystal.BernardiMarks
import Q484.SingleCrystal.Frobenius
import Q484.SingleCrystal.OrbitWindow
import Q484.SingleCrystal.PhysicalDirection

namespace Q484.JointCrystal
open Q484.Crystal Q484.Height Q484.Criterion Q484.Readout Q484.Signed Module
variable {I K F : Type} [LinearOrder I] [Finite I] [Finite (PairIndex I)]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))] [Field K] [CharZero K]
  [Field F] [CharZero F] [Algebra F K] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
variable {G N : Type} [AddCommGroup G] [Module ℚ G] [AddCommGroup N] [Module K N]
local notation "J" => PairIndex I
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

private theorem orbit_polar (R : G →ₗ[ℚ] G →ₗ[ℚ] K)
    (hs : ∀ x y, R x y = R y x) (x y : G) :
    R x y = heightPolar (fun z => R z z) x y := by
  simp only [heightPolar, map_add, LinearMap.add_apply, hs y x]
  ring

theorem signed_independent_orbit [IsAlgClosed K]
    {s : Basis (Fin 2) K N} {v : N →ₗ[K] N}
    {Q : G →ₗ[ℚ] K} {R : G →ₗ[ℚ] G →ₗ[ℚ] K} {P : Basis I ℚ G}
    {M : Type} [AddCommGroup M] [Module K M]
    (r : Basis (Fin 2) K M) (e : M ≃ₗ[K] N) (f : M →ₗ[K] M)
    (A : Matrix (Fin 2) (Fin 2) F)
    (p : ℕ) (hp : p.Prime) (frob : CurveFrobenius r s e f v A p)
    (n : ℤ) (hn : n ≠ 0) (t : I → K) (g : J → K) (d : ℕ) (hd : 0 < d)
    (W : WeierstrassCurve.Affine ℤ) (hs : ∀ x y, R x y = R y x)
    (marks : BernardiMarks W Q R P t g d)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hD : D.det = 1)
    (data : CurveOrbitWindow e₀ (scaledMarks (n : K)
      (fun i j => if j = 0 then Q (d • P i) else t i) g)
      (LinearMap.toMatrix s r e.symm.toLinearMap) U (rawFrame U D m)) :
    AlgebraicIndependent (matrixField F (LinearMap.toMatrix s s ((p : K)⁻¹ • v)))
      (directionEntries Q R hs P) := by
  obtain ⟨comm,href,hvol,hsep⟩ := frob.spec hp
  exact (signed_direction_physical r s e f v comm A href hvol p hp n hn Q R hs P
    (fun z => R z z) t g d hd W.b₂ (fun _ => orbit_polar R hs _ _) marks.pair hsep U hu
    (CurveTestWindow.physical e₀ _ _ U (U * D) _ (by rw [Matrix.det_mul,hD,mul_one])
      hu (curve_rawFrame_pure U D m) (data.toTests planes))).1

theorem SignedMarking.of_orbit
    {s : Basis (Fin 2) K N} {v : N →ₗ[K] N}
    {Q : G →ₗ[ℚ] K} {R : G →ₗ[ℚ] G →ₗ[ℚ] K} {P : Basis I ℚ G}
    {M : Type} [AddCommGroup M] [Module K M]
    (r : Basis (Fin 2) K M) (e : M ≃ₗ[K] N) (f : M →ₗ[K] M)
    (A : Matrix (Fin 2) (Fin 2) F)
    (p : ℕ) (hp : p.Prime) (frob : CurveFrobenius r s e f v A p)
    (n : ℤ) (hn : n ≠ 0) (t : I → K) (g : J → K) (d : ℕ) (hd : 0 < d)
    (W : WeierstrassCurve.Affine ℤ) (hs : ∀ x y, R x y = R y x)
    (marks : BernardiMarks W Q R P t g d)
    {Γ : Type} (planes : Q484.Spectral.PlanarInput Γ)
    (e₀ : ℤ) (U D : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I J → ℂ) (hu : U.det ≠ 0) (hD : D.det = 1)
    (data : CurveOrbitWindow e₀ (scaledMarks (n : K)
      (fun i j => if j = 0 then Q (d • P i) else t i) g)
      (LinearMap.toMatrix s r e.symm.toLinearMap) U (rawFrame U D m)) :
    SignedMarking F s v Q R P := by
  obtain ⟨comm,href,hvol,hsep⟩ := frob.spec hp
  exact .of_physical r e f comm A href hvol n hn
    (fun z => R z z) t g d hd W.b₂ (fun _ => orbit_polar R hs _ _) marks.pair hsep U hu
    (CurveTestWindow.physical e₀ _ _ U (U * D) _ (by rw [Matrix.det_mul,hD,mul_one])
      hu (curve_rawFrame_pure U D m) (data.toTests planes))

#print axioms SignedMarking.of_orbit

#print axioms signed_independent_orbit
end Q484.JointCrystal
