import Q484.Crystal.ExceptionComparisonSquare
import Q484.Crystal.ExceptionQuotient
import Q484.Crystal.ExceptionNeroFirstManyCohomology
open TensorProduct
namespace Q484.Crystal.NeroFirstCopy
open Module MulOpposite Q484.CrystalFull Q484.JointCrystal Q484.Spectral Q484.OneEquation
open scoped Classical
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 10000
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem firstManyOriginal (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] {F K α D : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [Field K] [CharZero K] [Algebra k K] [IsScalarTower ℚ k K] [IsAlgClosed K]
    [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] (dim : Module.finrank ℚ D = 4) (t : Finset α) (e : Fin t.card ≃ ↥t)

    {H : Type} [AddCommGroup H] [Module K H] (b : Basis (Fin 2) K H)
    (p : Dᵐᵒᵖ →+* Module.End K H) (hp : Function.Injective p)
    (ζ j : D)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hj : j * ζ = ζ ^ 2 * j) (hs : j ^ 2 = -1)
    (E : α → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module k (E i)]
    (d : ∀ i, Basis (Fin 2) k (E i)) (x : ∀ i, H ≃ₗ[K] (K ⊗[k] E i))
    (cup : ∀ i, (K ⊗[k] E i) →ₗ[K] (K ⊗[k] E i) →ₗ[K] K) (alt : ∀ i z, cup i z z = 0)
    (target : ∀ i, cup i ((d i).baseChange K 0) ((d i).baseChange K 1) = 1)
    (ref : ∀ i, cup i (x i (b 0)) (x i (b 1)) = 1)
    (w : F) (hw : w^2 = -3)
    (δ : ℂ) (hd : δ ≠ 0)
    (Ω : Fin t.card → M₂) (Ω' : Fin t.card × Fin 4 → M₂) (Ω₀ : M₂)
    (A : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) F)
    (B : Fin t.card × Fin 4 → Matrix (Fin 2) (Fin 2) ℚ)
    (hΩ : ∀ i, (Ω i).det = δ) (ha₀ : ∀ l, (A l).det = 1)
    (hB : ∀ l, (B l).det = 1)
    (period : ∀ l, (A l).map (algebraMap F ℂ) * Ω l.1 = Ω' l * (B l).map (Rat.castHom ℂ))
    (C : Matrix (Fin 2) (Fin 2) ℚ) (hΩ₀ : Ω₀.det = δ)
    (cm : !![algebraMap F ℂ w,0;0,-algebraMap F ℂ w] * Ω₀ =
      Ω₀ * C.map (Rat.castHom ℂ))
    (σ : F →+* K)
    (cl : Polynomial K →ₗ[K] H) (h0 : b 0 = cl 1) (h1 : b 1 = cl (-Polynomial.X))
    (pull : let u := (σ w-1)/2
      ∀ P : Polynomial K, p (op ζ) (cl P) = cl
        (P.comp (Polynomial.C u * Polynomial.X) * Polynomial.derivative (Polynomial.C u * Polynomial.X)))
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (T : Fin t.card × Fin 4 → Type) [∀ l, AddCommGroup (T l)] [∀ l, Module K (T l)]
    (f : ∀ l, Basis (Fin 2) K (T l)) (y : ∀ l, H ≃ₗ[K] T l)
    (q : ∀ l : Fin t.card × Fin 4, T l →ₗ[K] (K ⊗[k] E (e l.1)))
    (matrix : ∀ l, (LinearMap.toMatrix (f l) ((d (e l.1)).baseChange K) (q l)).transpose =
      ((firstQuotientScale l.2 : F) • A l).map σ)
    (nat : ∀ l z, q l (y l z) = x (e l.1) (p (op (firstQuotientArrow (2*ζ+1) j l.2)) z))
    (fixed : firstFixedWindows (fun l => (LinearMap.toMatrix b (f l) (y l).toLinearMap).transpose)
      δ Ω' Ω₀ A B σ)
    {κ : Type} (N : α → κ → Frame K) (index : α → κ ≃ D)
    (V : α → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (bB : ∀ i, Basis (Fin 2) k (V i)) (changeBasis : ∀ i, E i ≃ₗ[k] V i)
    (W : α → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (src : ∀ i, W i ≃ₗ[K] (K ⊗[k] V i))
    (v : ∀ i, κ → Module.End K (W i)) (red : ∀ i, H →ₗ[K] W i)
    (rN : ∀ i d, N i d = LinearMap.toMatrix ((bB i).baseChange K) ((bB i).baseChange K)
      ((src i).toLinearMap.comp ((v i d).comp (src i).symm.toLinearMap)))
    (quotNat : ∀ i ∈ t, ∀ z, (changeBasis i).toLinearMap.baseChange K (x i z) = src i (red i z))
    (comm : ∀ i ∈ t, ∀ d z, v i d (red i z) = red i (p (op (index i d)) z)) :
    Algebra.trdeg k (periodField k (endoEntries N) t) = ((3*t.card : ℕ) : Cardinal) := by
  let M := fun (i : α) (a : D) => LinearMap.toMatrix ((d i).baseChange K) ((d i).baseChange K)
    ((x i).toLinearMap.comp ((p (op a)).comp (x i).symm.toLinearMap))
  rw [exceptionQuotient k N M t index (fun i => exceptionInversePullback (bB i) (d i) (changeBasis i))
    (by
      intro i hi a
      rw [rN]
      exact exceptionComparisonSquare (bB i) (d i) (changeBasis i) (src i) (x i) (red i)
        (quotNat i hi) (v i a) (p (op (index i a))) (comm i hi a))]
  exact firstManyCohomology k dim M t e b p hp ζ j hζ hj hs (fun i => K ⊗[k] E i)
    (fun i => (d i).baseChange K) x (fun _ _ => rfl) cup alt target ref w hw δ hd
    Ω Ω' Ω₀ A B hΩ ha₀ hB period C hΩ₀ cm σ cl h0 h1 pull flux seed T f y q matrix nat fixed

#print axioms firstManyOriginal
end Q484.Crystal.NeroFirstCopy
