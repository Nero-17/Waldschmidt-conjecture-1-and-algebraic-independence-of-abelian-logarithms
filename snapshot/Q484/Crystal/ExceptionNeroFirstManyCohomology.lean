import Q484.Crystal.ExceptionNeroFirstRowArrow
import Q484.Crystal.ExceptionNeroFirstCrystalDiag
namespace Q484.Crystal.NeroFirstCopy
open Module MulOpposite Q484.CrystalFull Q484.JointCrystal Q484.Spectral Q484.OneEquation
open scoped Classical
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 10000
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem firstColumnsField {K α D : Type} [Field K] (N : α → D → Frame K) :
    endoEntries (fun i a => (N i a).transpose) = endoEntries N := by
  funext i
  ext z
  constructor <;> rintro ⟨⟨a,r,s⟩,rfl⟩ <;> exact ⟨(a,s,r),rfl⟩

theorem firstManyCohomology (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] {F K α D : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [Field K] [CharZero K] [Algebra k K] [IsScalarTower ℚ k K] [IsAlgClosed K]
    [Ring D] [Algebra ℚ D] [FiniteDimensional ℚ D] (dim : Module.finrank ℚ D = 4) (N : α → D → Frame K) (t : Finset α) (e : Fin t.card ≃ ↥t)

    {H : Type} [AddCommGroup H] [Module K H] (b : Basis (Fin 2) K H)
    (p : Dᵐᵒᵖ →+* Module.End K H) (hp : Function.Injective p)
    (ζ j : D)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hj : j * ζ = ζ ^ 2 * j) (hs : j ^ 2 = -1)
    (E : α → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    (d : ∀ i, Basis (Fin 2) K (E i)) (x : ∀ i, H ≃ₗ[K] E i)
    (entries : ∀ i a, N i a = LinearMap.toMatrix (d i) (d i)
      ((x i).toLinearMap.comp ((p (op a)).comp (x i).symm.toLinearMap)))
    (cup : ∀ i, E i →ₗ[K] E i →ₗ[K] K) (alt : ∀ i z, cup i z z = 0)
    (target : ∀ i, cup i (d i 0) (d i 1) = 1)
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
    (q : ∀ l : Fin t.card × Fin 4, T l →ₗ[K] E (e l.1))
    (matrix : ∀ l, (LinearMap.toMatrix (f l) (d (e l.1)) (q l)).transpose =
      ((firstQuotientScale l.2 : F) • A l).map σ)
    (nat : ∀ l z, q l (y l z) = x (e l.1) (p (op (firstQuotientArrow (2*ζ+1) j l.2)) z))
    (fixed : firstFixedWindows (fun l => (LinearMap.toMatrix b (f l) (y l).toLinearMap).transpose)
      δ Ω' Ω₀ A B σ) :
    Algebra.trdeg k (periodField k (endoEntries N) t) = ((3*t.card : ℕ) : Cardinal) := by
  have sq : (σ w)^2 = -3 := by rw [← map_pow,hw,map_neg,map_ofNat]
  obtain ⟨ρ,_,rows,diag⟩ := firstCrystalDiag b p hp ζ (σ w) sq cl h0 h1 pull
  let U := fun i => (LinearMap.toMatrix b (d i) (x i).toLinearMap).transpose
  have h (i : α) := firstRowAtLift b p (d i) (x i) (cup i) (alt i) (target i) (ref i)
  rw [← firstColumnsField N]
  refine firstManyEquality k dim _ t e ρ ζ j U hζ hj hs (fun i => (h i).1) ?_ w hw δ hd
    Ω Ω' Ω₀ A B hΩ ha₀ hB period C hΩ₀ cm σ diag flux seed _ ?_ fixed
  · intro i a
    rw [entries,rows]
    exact (h i).2 a
  · intro l
    rw [← matrix,rows]
    exact firstRowArrow b (d (e l.1)) (f l) (x (e l.1)) (y l) (q l) _ (nat l)

#print axioms firstManyCohomology
end Q484.Crystal.NeroFirstCopy
