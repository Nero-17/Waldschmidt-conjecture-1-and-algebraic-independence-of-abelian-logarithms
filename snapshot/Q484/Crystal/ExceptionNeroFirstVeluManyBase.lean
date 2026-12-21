import Q484.Crystal.ExceptionNeroFirstVeluManyPoint
import Q484.Crystal.ExceptionNeroFirstVeluBaseExplicit
import Q484.Crystal.ExceptionNeroFirstIsogeny

namespace Q484.Crystal.NeroFirstCopy
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightFull Q484.HeightGrid Q484.Height.MarkedProjectionData
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

theorem firstVeluManyBase {F I : Type} [Field F] [NumberField F] [Algebra F ℂ]
    [Countable I] {base : I ⊕ (I × Fin 4) → AbelianVariety F}
    {extn : ∀ r, VectorExtension (base r)}
    {emb : ∀ r, (base r).variety.left ⟶ space (Fin 3) F} [∀ r, IsClosedImmersion (emb r)]
    {s : ∀ r i, standardObject (base r) (emb r) i ⟶ (extn r).total}
    {c g₂ : I ⊕ (I × Fin 4) → F}
    (data : ∀ r, MarkedArchClassical (extn r) (emb r) (s r) (c r) (g₂ r))
    {P U : I ⊕ (I × Fin 4) → Type} [∀ r, AddCommGroup (P r)] [∀ r, AddCommGroup (U r)]
    (proj : ∀ r, ℂ →+ P r)
    (ker : ∀ r z, proj r z = 0 ↔ ∃ v, (data r).Λ v = z)
    (onto : ∀ r, Function.Surjective (proj r))
    (tx : ∀ r, U r ≃+ P r)
    (vc : ∀ l : I × Fin 4, U (.inl l.1) →+ U (.inr l))
    (dualC : ∀ l : I × Fin 4, U (.inr l) →+ U (.inl l.1))
    (degree : ∀ l z, dualC l (vc l z) = firstDenominator l.2 ^ 2 • z)
    (a : I × Fin 4 → ℂ)
    (uniform : ∀ l z, vc l ((tx (.inl l.1)).symm (proj (.inl l.1) z)) =
      (tx (.inr l)).symm (proj (.inr l) (a l*z))) :
    ∃ b : ∀ l : I × Fin 4, (base (.inl l.1)).pointsOver ℂ →+ (base (.inr l)).pointsOver ℂ,
      (∀ l z, b l ((data (.inl l.1)).projC z) = (data (.inr l)).projC (a l*z)) ∧
      (∀ l, a l ≠ 0) ∧ (∃ q : ℂ, ∀ l, b l ((data (.inl l.1)).projC q) ≠ 0) ∧
      ∃ e : ∀ l, (b l).ker ≃+ (vc l).ker, ∀ l (x : (b l).ker) z,
        (data (.inl l.1)).projC z = x.val → tx (.inl l.1) (e l x).val = proj (.inl l.1) z := by
  have k r z := ((data r).exactness z).trans (ker r z).symm
  choose b hb he using fun l : I × Fin 4 =>
    firstVeluBaseExplicit (data (.inl l.1)).projC (data (.inr l)).projC
      (proj (.inl l.1)) (proj (.inr l)) (tx (.inl l.1)) (tx (.inr l)) (vc l) (a l)
      (data (.inl l.1)).onto (data (.inr l)).onto (onto _) (onto _) (k _) (k _) (uniform l)
  have ha (l : I × Fin 4) : a l ≠ 0 := by
    intro hz
    have hn (j : Fin 4) : (firstDenominator j ^ 2 : ℕ) ≠ 0 := by fin_cases j <;> decide
    have nc : ((firstDenominator l.2 ^ 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn l.2
    apply Set.not_countable_univ (α := ℝ)
    apply ((Set.countable_range (data (.inl l.1)).Λ).preimage Complex.ofReal_injective).mono
    intro x _
    apply (ker (.inl l.1) (x : ℂ)).mp
    let z := (x : ℂ) / ((firstDenominator l.2 ^ 2 : ℕ) : ℂ)
    have h := uniform l z
    rw [hz,zero_mul,map_zero,map_zero] at h
    have d := degree l ((tx (.inl l.1)).symm (proj (.inl l.1) z))
    rw [h,map_zero] at d
    have w := congrArg (tx (.inl l.1)) d.symm
    rw [map_nsmul,AddEquiv.apply_symm_apply,map_zero,← map_nsmul,nsmul_eq_mul] at w
    have eq : ((firstDenominator l.2 ^ 2 : ℕ) : ℂ) * z = (x : ℂ) := by
      unfold z
      field_simp
    rwa [eq] at w
  choose e h using he
  exact ⟨b,hb,ha,firstVeluManyPoint data b a ha hb,e,h⟩

#print axioms firstVeluManyBase
end Q484.Crystal.NeroFirstCopy
