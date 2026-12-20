import Q484.HeightFull.VectorArchInput
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height Q484.AddGraph
open scoped CategoryTheory.MonObj Classical
set_option maxRecDepth 12000
variable {L : Type} [Field L] [NumberField L] {A : AbelianVariety L}

omit [NumberField L] in
private theorem archFamilyAt (D : Algebra L ℂ → Prop)
    (family : ∀ σ : L →+* ℂ, D σ.toAlgebra) (a : Algebra L ℂ) : D a := by
  have h : (algebraMap L ℂ).toAlgebra = a := by
    have hs : (algebraMap L ℂ).toAlgebra.toSMul = a.toSMul := by
      ext x y
      exact (Algebra.smul_def x y).symm
    cases a
    unfold RingHom.toAlgebra RingHom.toAlgebra'
    congr 1
  exact h ▸ family (algebraMap L ℂ)

omit [NumberField L] in
theorem markedArchFamilyAt (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total) (c g₂ : L)
    (family : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; MarkedArchClassical E e s c g₂)
    [a : Algebra L ℂ] : Nonempty (MarkedArchClassical E e s c g₂) :=
  archFamilyAt (L:=L) (fun b => letI : Algebra L ℂ := b; Nonempty (MarkedArchClassical E e s c g₂))
    (fun σ => ⟨family σ⟩) a

theorem vectorArchFamilyAt (e : A.variety.left ⟶ space (Fin 3) L)
    (W : WeierstrassCurve.Affine L)
    (ell : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; ((W.baseChange L).baseChange ℂ).toProjective.IsElliptic)
    (family : ∀ σ : L →+* ℂ, letI := σ.toAlgebra; letI := ell σ; VectorArchInput (A:=A) e W)
    [a : Algebra L ℂ] [((W.baseChange L).baseChange ℂ).toProjective.IsElliptic] :
    Nonempty (VectorArchInput (A:=A) e W) := by
  have h := archFamilyAt (L:=L) (fun b => letI : Algebra L ℂ := b
    ∀ hE : ((W.baseChange L).baseChange ℂ).toProjective.IsElliptic, letI := hE;
      Nonempty (VectorArchInput (A:=A) e W)) (fun σ _ => ⟨family σ⟩) a
  exact h inferInstance

#print axioms markedArchFamilyAt
#print axioms vectorArchFamilyAt
end Q484.HeightFull
