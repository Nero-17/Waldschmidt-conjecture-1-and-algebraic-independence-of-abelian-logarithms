import Q484.Crystal.ExceptionNeroFirstManyLower
import Q484.Crystal.ExceptionNeroFirstQuadraticPeriod
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.JointCrystal Q484.Spectral Q484.OneEquation
open scoped Classical
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem firstManyPhysical (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] {F K α D : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [Field K] [CharZero K] [Algebra k K] [IsScalarTower ℚ k K] [IsAlgClosed K]
    [Ring D] [Algebra ℚ D] (N : α → D → Frame K) (t : Finset α) (e : Fin t.card ≃ ↥t)
    (ρ : D →ₐ[ℚ] Frame K) (ζ j : D) (U : α → Frame K)
    (hζ : ζ ^ 2 + ζ + 1 = 0) (hj : j * ζ = ζ ^ 2 * j) (hs : j ^ 2 = -1)
    (det : ∀ i, (U i).det = 1) (inter : ∀ i x, U i * N i x = ρ x * U i)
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
    (diag : ρ (2*ζ+1) = !![σ w,0;0,-σ w])
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (available : ∀ a : K, a ≠ 0 → ρ j = !![0,a^2;-(a^2)⁻¹,0] →
      let X := fun i => !![a⁻¹,0;0,a] * U (e i)
      ∀ detX : ∀ i, (X i).det = 1,
      let L := IntermediateField.adjoin ℚ ({w} : Set F)
      letI : Algebra L K := (σ.comp (algebraMap L F)).toAlgebra
      firstActualWindows (⟨w,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton w)⟩ : L)
        δ Ω' Ω₀ A B σ (fun _ => a) (fun i => ⟨X i,detX i⟩)) :
    ((3*t.card : ℕ) : Cardinal) ≤ Algebra.trdeg k (periodField k (endoEntries N) t) := by
  have sq : (σ w)^2 = -3 := by rw [← map_pow, hw, map_neg, map_ofNat]
  have ne : σ w ≠ -σ w := by
    intro he
    have hz0 : σ w = 0 := by linear_combination he / 2
    rw [hz0] at sq
    norm_num at sq
  obtain ⟨_,anti,jsq⟩ := exceptionSpecialOriginN6 ζ j hζ hj hs
  obtain ⟨a,ha,swap,_⟩ := exceptionTwoReferenceN6 ρ (2*ζ+1) j
    ((pow_two j).symm.trans jsq) anti _ ne diag
  let X := fun i => !![a⁻¹,0;0,a] * U (e i)
  have h (i : Fin t.card) := exceptionTwoNormalizeN6 (U (e i)) (N (e i) (2*ζ+1))
    (N (e i) j) a (a^2) (σ w) (-σ w) (det _) ha rfl
    (by rw [inter,diag]) (by rw [inter,swap])
  have hdX : ∀ i, (X i).det = 1 := fun i => (h i).1
  have ind : AlgebraicIndependent k (neroEvenEntry X) :=
    firstQuadraticPeriod k w hw δ hd Ω Ω' Ω₀ A B hΩ ha₀ hB period C hΩ₀ cm σ
      (fun _ => a) (fun _ => ha) (fun i => ⟨X i,hdX i⟩) flux seed (available a ha swap hdX)
  let P := periodField k (endoEntries N) t
  have mem (i : Fin t.card) (d : D) (r s : Fin 2) : N (e i) d r s ∈ P :=
    IntermediateField.subset_adjoin k _
      (Set.mem_iUnion.mpr ⟨(e i).val, Set.mem_iUnion.mpr ⟨(e i).property, ⟨(d,r,s),rfl⟩⟩⟩)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : k) (by decide : 0 < (2 : ℕ))
  have eq : (σ w)^2 = (algebraMap k K z)^2 := by rw [sq,← map_pow,hz,map_neg,map_ofNat]
  have hzF : σ w ∈ P := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with he | he
    · rw [he]; exact IntermediateField.algebraMap_mem P z
    · rw [he]; exact P.neg_mem (IntermediateField.algebraMap_mem P z)
  by_contra! low
  obtain ⟨p,hp,Y,_,hy⟩ := exceptionNeroEvenQuaternion k X P low hdX _ _ hzF (P.neg_mem hzF)
    ne (fun i => N (e i) (2*ζ+1)) (fun i => N (e i) j)
    (fun i => (h i).2.1) (fun i => (h i).2.2) (fun i => mem i _) (fun i => mem i _)
  exact hy ((algebraicIndependent_iff.mp ind p hp) ▸ map_zero _)

#print axioms firstManyPhysical
end Q484.Crystal.NeroFirstCopy
