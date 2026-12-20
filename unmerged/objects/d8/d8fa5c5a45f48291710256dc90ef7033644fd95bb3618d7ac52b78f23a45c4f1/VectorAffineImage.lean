import Q484.Geometry.ProperFunctions
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem vectorAffineImage {K F : Type} [Field K] [Field F] [Algebra K F]
    {U W : Over (Spec (.of K))} (a : W ⟶ U) (s w : F)
    (j : Γ(W.left, ⊤) →+* F)
    (const : ∀ k : K, j (baseConstant W k) = algebraMap K F k)
    (x y : Γ(U.left, ⊤)) (hx : j (a.left.appTop x) = s/w)
    (hy : j (a.left.appTop y) = w⁻¹) :
    ∀ P : MvPolynomial (Fin 2) K, ∃ v : Γ(U.left, ⊤),
      j (a.left.appTop v) = aeval ![s/w,w⁻¹] P := by
  intro P
  induction P using MvPolynomial.induction_on with
  | C k =>
    refine ⟨baseConstant U k,?_⟩
    rw [aeval_C,← const]
    apply congrArg j
    change (a.left ≫ U.hom).appTop ((Scheme.ΓSpecIso (.of K)).inv k) = _
    rw [Over.w a]
    rfl
  | add P Q hP hQ =>
    obtain ⟨v,hv⟩ := hP
    obtain ⟨u,hu⟩ := hQ
    exact ⟨v+u,by rw [map_add,map_add,hv,hu,map_add]⟩
  | mul_X P i hP =>
    obtain ⟨v,hv⟩ := hP
    refine ⟨v * ![x,y] i,?_⟩
    rw [map_mul,map_mul,hv,map_mul,aeval_X]
    apply congrArg (fun z => aeval ![s/w,w⁻¹] P * z)
    fin_cases i
    · exact hx
    · exact hy

#print axioms vectorAffineImage
end Q484.HeightFull
