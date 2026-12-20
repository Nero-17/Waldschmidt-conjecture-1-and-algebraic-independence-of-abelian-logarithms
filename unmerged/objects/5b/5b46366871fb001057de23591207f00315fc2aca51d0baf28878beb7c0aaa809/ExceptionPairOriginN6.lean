import Q484.Crystal.ExceptionWindowBounds

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal MvPolynomial
open Filter Q484.Height Q484.General Q484.Main Q484.Scales Q484.Stopping Q484.Upper Q484.Criterion

/-- The two moving systems use the same CM parameter. Only the lower
bound is needed, so no algebraic realization of the moving action is used. -/
theorem exceptionPairOriginN6 {K ι : Type} [Field K] [CharZero K]
    (k : Type) [Field k] [CharZero k] [Algebra k K]
    [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]
    (M : Fin 2 → ι → Frame K) (A : ι → Frame K)
    (spanA : Submodule.span K (Set.range A) = ⊤)
    (X : Fin 2 → Frame K) (detX : ∀ r, (X r).det = 1)
    (intertwine : ∀ r d, X r * A d = M r d * X r)
    {F : Type} [Field F] [NumberField F]
    {Ω : Type} [Field Ω] [Algebra F Ω] [DecidableEq Ω] [Algebra Ω ℂ] [Normal F Ω]
    {E₀ : Option (Fin 2) → WeierstrassCurve.Affine F}
    {betti : ∀ i, CurveBetti (E₀ i) Ω}
    {A₀ : Frame ℂ} {U₀ : Fin 2 → Frame ℂ}
    (data : ManyFullWindowInput betti X A₀ U₀)
    (hg : ∀ᶠ l in cofinite, GoodPlace betti l)
    (hf : A₀.det ≠ 0) (he₀ : ∀ i, A₀.det = (U₀ i).det)
    (c : K) (memA : ∀ d i j, A d i j ∈ IntermediateField.adjoin k {c}) :
    (6 : Cardinal) ≤ Algebra.trdeg k (periodField k (endoEntries M) Finset.univ) + 1 := by
  let order : Fin (3 * 2) ≃ Fin 2 × Fin 3 :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod])
  have h := many_standard (manyNode_independent k X (data.test hg hf he₀ detX))
  let P := periodField k (endoEntries M) Finset.univ
  let L := IntermediateField.adjoin k {c}
  have hm (r : Fin 2) (d : ι) (i j : Fin 2) : M r d i j ∈ P := by
    apply IntermediateField.subset_adjoin k _
    exact Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨Finset.mem_univ _, ⟨(d,i,j),rfl⟩⟩⟩
  have low := cmReferenceLower (P ⊔ L) A M
    (fun r d i j => (show P ≤ P ⊔ L from le_sup_left) (hm r d i j))
    spanA X detX intertwine (chartIndex (fun _ => true) ∘ order)
    (h.comp order order.injective)
    (fun d i j => (show L ≤ P ⊔ L from le_sup_right) (memA d i j))
  simpa [P] using cmReferenceCost P c (s := 2) low

#print axioms exceptionPairOriginN6
end Q484.Crystal
