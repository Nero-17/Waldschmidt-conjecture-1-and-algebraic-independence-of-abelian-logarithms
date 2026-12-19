import Q484.Crystal.ExceptionNeroFirstRedEnd
open TensorProduct
namespace Q484.Crystal.NeroFirstCopy
open Module MulOpposite Q484.CrystalFull Q484.JointCrystal Q484.Spectral Q484.OneEquation
open scoped Classical
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 10000
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ



theorem firstPeriodCongrOn (k : Type) [Field k] {K α : Type} [Field K] [Algebra k K]
    (U V : α → Set K) (t : Finset α) (h : ∀ i ∈ t, U i = V i) :
    periodField k U t = periodField k V t := by
  unfold periodField
  congr 1
  exact Set.iUnion_congr fun i => Set.iUnion_congr fun hi => h i hi

theorem firstEndoTransport (k : Type) [Field k] {K α D : Type} [Field K] [CharZero K]
    [Algebra k K] [Ring D] (t : Finset α)
    {H : Type} [AddCommGroup H] [Module K H] (p : Dᵐᵒᵖ →+* Module.End K H)
    (V : α → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (bB : ∀ i, Basis (Fin 2) k (V i))
    (W : α → Type) [∀ i, AddCommGroup (W i)] [∀ i, Module K (W i)]
    (src : ∀ i, W i ≃ₗ[K] (K ⊗[k] V i)) (red : ∀ i, H ≃ₗ[K] W i)
    {S : α → Type} (inc : ∀ i, S i → D)
    (clear : ∀ i d, ∃ n : ℕ, n ≠ 0 ∧ ∃ s, inc i s = n • d)
    (u : ∀ i, S i → Module.End K (W i))
    (comm : ∀ i ∈ t, ∀ s z, u i s (red i z) = red i (p (op (inc i s)) z)) :
    periodField k (fun i => Set.range (fun z : S i × Fin 2 × Fin 2 =>
      LinearMap.toMatrix ((bB i).baseChange K) ((bB i).baseChange K)
        ((src i).toLinearMap.comp ((u i z.1).comp (src i).symm.toLinearMap)) z.2.1 z.2.2)) t =
    periodField k (endoEntries (fun i d => firstOriginalEntries (bB i) (src i)
      (firstRedEnd p (red i)) d)) t := by
  rw [← firstIntegralPlaces k (fun i => firstOriginalEntries (bB i) (src i)
    (firstRedEnd p (red i))) inc clear t]
  apply firstPeriodCongrOn
  intro i hi
  apply congrArg Set.range
  funext z
  rw [firstRedEnd_integral p (red i) (inc i z.1) (u i z.1) (comm i hi z.1)]
  rfl

#print axioms firstEndoTransport
end Q484.Crystal.NeroFirstCopy
