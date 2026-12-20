import Q484.MixedSlots.ThreeGridZeroRawTransferN7
import Q484.CrystalFull.JetHeightBaseMap
namespace Q484.MixedSlots
open Q484.Local Q484.Mixed Q484.Smooth Q484.Arch Q484.ChartPhysical MvPolynomial
open Q484.CrystalFull
open scoped Classical
set_option maxHeartbeats 2200000

theorem threeGridRenameIntegralN7 {K I : Type} [Field K] (A : Subring K)
    (f : I → I) (P : MvPolynomial I K) (hp : P ∈ jetIntegral I A) :
    rename f P ∈ jetIntegral I A := by
  have h : (rename f : MvPolynomial I K →ₐ[K] MvPolynomial I K).toRingHom =
      eval₂Hom (C : K →+* MvPolynomial I K) (fun i => X (f i)) := by
    apply ringHom_ext <;> intro i <;> simp
  change (rename f : MvPolynomial I K →ₐ[K] MvPolynomial I K).toRingHom P ∈ _
  rw [h,P.as_sum,map_sum]
  apply (jetIntegral I A).sum_mem
  intro m _
  rw [eval₂Hom_monomial]
  refine (jetIntegral I A).mul_mem (jetIntegral_C A (hp m)) ?_
  exact (jetIntegral I A).prod_mem (fun i _ => (jetIntegral I A).pow_mem (jetIntegral_X A (f i)) _)

theorem threeGridZeroRawIntegralN7 {K L Ω ι V : Type}
    [Field K] [NumberField K] [Field L] [CharZero L] [Algebra L K]
    [Fintype ι] [Fintype V] {d : ℕ}
    (J : ℕ) (r₁ r₂ : ι → Fin d → MvPolynomial V L) (g₂ : ι → L)
    (q : Ω → MvPolynomial (V ⊕ (ι × Fin 3)) L) (b : ℕ)
    (integral : ∀ t a, (∑ i, a i) ≤ J → ∀ m n,
      IsIntegral ℤ ((b:L) * (((threeGridTaylor (threeGridManyFieldN6 r₁ r₂ g₂)
        (q t) a).coeff m).coeff n))) :
    ∀ s, C (b:K) * threeGridZeroRawF J r₁ r₂ g₂ q s ∈
      jetIntegral _ (integralClosure ℤ K).toSubring := by
  rintro ⟨t,a,m⟩
  let P := (threeGridTaylor (threeGridManyFieldN6 r₁ r₂ g₂) (q t) a.val).coeff m
  have hP : C (b:L) * P ∈ jetIntegral _ (integralClosure ℤ L).toSubring := by
    intro n
    rw [coeff_C_mul]
    exact integral t a.val (Nat.le_of_lt_succ a.property) m n
  have h := threeGridRenameIntegralN7 _ (fun i : ι × Fin 3 =>
    (i.1, (![2,0,1] : Fin 3 → Fin 3) i.2)) _ (jetIntegral_map (algebraMap L K) hP)
  rw [map_mul,map_C,map_natCast,map_mul,rename_C] at h
  exact h

#print axioms threeGridZeroRawIntegralN7
end Q484.MixedSlots
