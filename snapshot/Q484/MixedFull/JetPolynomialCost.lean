import Q484.PositiveSection.ZeroWordPresentation
import Q484.Readout.FlowLift
import Q484.MixedFull.GridJetValues

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Local Q484.PositiveSection Q484.Readout Q484.Spread Q484.AddGauss MvPolynomial
noncomputable section
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {K ρ U : Type} [Field K] [Fintype ρ] {n : ℕ}
    (W : Fin n → ρ → MvPolynomial ρ K) (q : U → MvPolynomial ρ K)

def mixedJetPoly (u : U) (k : Fin n → ℕ) : MvPolynomial ρ K :=
  zeroWordSum (fun _ a t => wordDeriv (fun i p => ∑ j, W i j * pderiv j p) a (q t)) u k

theorem mixedJetPoly_cost [NumberField K] (J d e : ℕ) (H G : ℝ)
    (hd : ∀ u, (q u).totalDegree ≤ d)
    (he : ∀ i j, (W i j).totalDegree ≤ e)
    (hq : jointEnvelope (K := K) (fun z => ∃ u j, (q u).coeff j = z) H)
    (hw : jointEnvelope (K := K) (fun z => ∃ i j a, (W i j).coeff a = z) G) :
    (∀ u (k : ↥(discIndices n J)), (mixedJetPoly W q u k.val).totalDegree ≤ d + J*e) ∧
    jointEnvelope (K := K) (fun z => ∃ u, ∃ k : ↥(discIndices n J), ∃ j,
      (mixedJetPoly W q u k.val).coeff j = z) (zeroWordHeight ρ n J d e H G) := by
  let V := fun (m : ℕ) (a : Fin m → Fin n) (u : U) =>
    wordDeriv (fun i p => ∑ j, W i j * pderiv j p) a (q u)
  obtain ⟨hdeg,hcost⟩ := zeroJetDerivative W q J d e H G hd he hq hw
  exact ⟨zeroWordSum_degree V J _ hdeg, zeroWordSum_envelope V J _ hcost⟩

theorem mixedJetPoly_eval {R F L : Type} [CommRing R] [Algebra K R]
    [Field F] [Algebra K F] [Field L] [Algebra K L]
    (x : ρ → R) (D : Fin n → Derivation K R R)
    (hW : ∀ i j, aeval x (W i j) = D i (x j))
    (ev : R →ₐ[K] F) (σ : F →ₐ[K] L) (u : U) (k : Fin n → ℕ) :
    σ (algebraicJet (fun i => D i) ev (aeval x (q u)) k) =
      aeval (fun j => σ (ev (x j))) (mixedJetPoly W q u k) := by
  have eq : (σ.comp ev).comp (aeval (R := K) x) =
      aeval (R := K) (fun j => σ (ev (x j))) := by
    ext i
    simp only [AlgHom.comp_apply, aeval_X]
  rw [← eq]
  simp only [mixedJetPoly, zeroWordSum, algebraicJet, wordCoefficient, map_sum,
    flowLift_word x D W (fun i j => (hW i j).symm), apply_ite, map_zero,
    map_natCast, map_mul, AlgHom.comp_apply, aeval_C, map_inv₀,
    AlgHom.commutes, div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp [mul_comm]

theorem mixedJetPoly_section {A : AbelianVariety K} {E : VectorExtension A}
    {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ) :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U)),
    (∀ i j, aeval C.coord (W i j) = D i (C.coord j)) →
    ∀ {F L : Type} [Field F] [Algebra K F] [Field L] [Algebra K L]
      (σ : F →ₐ[K] L) (y : E.ambientPoints F) (hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ C.U)
      (u : U) (k : Fin n → ℕ),
      σ (sectionJet C (fun i => D i) y hy (aeval C.coord (q u)) k) =
        aeval (fun i => σ (sectionValue C.U (C.coord i) y.toMul.left hy))
          (mixedJetPoly W q u k) := by
  let _ := (sectionConstants C).toAlgebra
  intro D hW F L _ _ _ _ σ y hy u k
  let ev : Γ(E.total.left,C.U) →ₐ[K] F :=
    { sectionRing C y.toMul hy with commutes' := sectionRing_constants C y.toMul hy }
  exact mixedJetPoly_eval W q C.coord D hW ev σ u k

end
end Q484.Mixed
