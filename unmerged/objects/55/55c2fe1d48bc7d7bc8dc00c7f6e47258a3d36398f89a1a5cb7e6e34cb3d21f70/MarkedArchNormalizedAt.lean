import Q484.HeightFull.VectorArchInput
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height Q484.AddGraph
open scoped CategoryTheory.MonObj Classical
set_option maxRecDepth 12000
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}

omit [NumberField L] in
private theorem normalizedFamilyAt (D : Algebra L ℂ → Prop)
    (family : ∀ σ : L →+* ℂ, D σ.toAlgebra) (a : Algebra L ℂ) : D a := by
  have h : (algebraMap L ℂ).toAlgebra = a := by
    have hs : (algebraMap L ℂ).toAlgebra.toSMul = a.toSMul := by
      ext x y
      exact (Algebra.smul_def x y).symm
    cases a
    unfold RingHom.toAlgebra RingHom.toAlgebra'
    congr 1
  exact h ▸ family (algebraMap L ℂ)

variable (e : A.variety.left ⟶ space (Fin 3) L)
    (W : WeierstrassCurve.Affine L)
    (ell : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; ((W.baseChange L).baseChange ℂ).toProjective.IsElliptic)
    (family : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; letI := ell σ;
      ∃ r : VectorArchInput (A:=A) e W, ∀ z, r.S z ≠ 0 →
      HasDerivAt (fun w => deriv r.S w / r.S w) (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z)

include family in
theorem vectorArchNormalizedAt [a : Algebra L ℂ] [((W.baseChange L).baseChange ℂ).toProjective.IsElliptic] :
    ∃ r : VectorArchInput (A:=A) e W, ∀ z, r.S z ≠ 0 →
      HasDerivAt (fun w => deriv r.S w / r.S w) (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z := by
  have h := normalizedFamilyAt (L:=L) (fun b => letI : Algebra L ℂ := b
    ∀ hE : ((W.baseChange L).baseChange ℂ).toProjective.IsElliptic, letI := hE;
      ∃ r : VectorArchInput (A:=A) e W, ∀ z, r.S z ≠ 0 →
      HasDerivAt (fun w => deriv r.S w / r.S w) (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z) (fun σ _ => family σ) a
  exact h inferInstance

noncomputable def vectorArchNormalizedInputs (data : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; letI := ell σ;
      ∃ r : VectorArchInput (A:=A) e W, ∀ z, r.S z ≠ 0 →
      HasDerivAt (fun w => deriv r.S w / r.S w) (-(⟨r.a,r.b,r.hi⟩ : PeriodPair).weierstrassP z) z) :
    ∀ σ : L →+* ℂ, letI := σ.toAlgebra; letI := ell σ; VectorArchInput (A:=A) e W :=
  fun σ => Classical.choose (data σ)

#print axioms vectorArchNormalizedAt
#print axioms vectorArchNormalizedInputs
end Q484.HeightFull
