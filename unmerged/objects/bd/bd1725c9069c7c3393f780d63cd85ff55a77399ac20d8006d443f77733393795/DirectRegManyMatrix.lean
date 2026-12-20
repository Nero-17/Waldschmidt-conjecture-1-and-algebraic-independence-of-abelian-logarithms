import Q484.SignedFull.DirectFinalJetMap
import Q484.SignedFull.DirectRegManyJet

namespace Q484.Signed.Direct
open Q484.JointCrystal Q484.Crystal Q484.CrystalFull Q484.Criterion Matrix MvPolynomial
noncomputable section
set_option maxRecDepth 8192
variable {I J S F K : Type} [Field F] [Field K]

def transportedJetLinear (B : S → Frame K) (curve : I → S)
    (n : ℕ) (l : I → Fin 2 → K) (g : J → K) (row col : J → I) (χ q : I → K)
    (u : S) : (Col I J → K) →ₗ[K] (Col I J → K) where
  toFun x := transportedJet B curve n l g row col χ q x u
  map_add' x y := by
    funext j
    cases j <;> simp [transportedJet, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  map_smul' t x := by
    funext j
    cases j <;> simp [transportedJet, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

variable [Fintype (Col I J)] [DecidableEq (Col I J)]
theorem finalJetMatrix_map_many (φ : F →+* K) (curve : I → S) (u : S) (n : ℕ)
    (row col : J → I) (χ q : I → MvPolynomial (FinalParam I J S) F)
    (m : MarkIndex I J → K) (B : S → Frame K) :
    let z := manyEntries m B
    (finalJetMatrix F curve u n row col χ q).map (eval₂Hom φ z) =
      LinearMap.toMatrix' (transportedJetLinear B curve n (fun t k => m (.inl (t,k)))
        (fun t => m (.inr t)) row col (eval₂Hom φ z ∘ χ) (eval₂Hom φ z ∘ q) u) := by
  intro z
  ext i j : 1
  rw [Matrix.map_apply, LinearMap.toMatrix'_apply]
  exact finalJetMatrix_map_entry φ curve u n row col χ q m B i j

theorem finalJetMatrix_mulVec_many (φ : F →+* K) (curve : I → S) (u : S) (n : ℕ)
    (row col : J → I) (χ q : I → MvPolynomial (FinalParam I J S) F)
    (m : MarkIndex I J → K) (B : S → Frame K) (x : Col I J → K) :
    let z := manyEntries m B
    (finalJetMatrix F curve u n row col χ q).map (eval₂Hom φ z) *ᵥ x =
      transportedJet B curve n (fun t k => m (.inl (t,k)))
        (fun t => m (.inr t)) row col (eval₂Hom φ z ∘ χ) (eval₂Hom φ z ∘ q) x u := by
  intro z
  rw [finalJetMatrix_map_many φ curve u n row col χ q m B, LinearMap.toMatrix'_mulVec]
  rfl

theorem manyWordPoint_identity {E : Type} [NormedField E] [CharZero E]
    [Fintype S] [DecidableEq S] {N : ℕ} (a : ManyNode S N) (fp fa : E) :
    manyWordPoint (fun _ => (1 : Frame E)) a fp fa =
      fun j => j.elim (fp/fa) (manyEntries (fun i : Fin 2 × Fin 2 => (1 : Frame E) i.1 i.2)
        (manyNodeMatrix E a) ∘ manySlot) := by
  rw [← manyJetPoint_eq _ _ _ _ (fun _ => Matrix.det_one)]
  have e : (fun s => (1 : Frame E)⁻¹ * manyNodeMatrix E a s) = manyNodeMatrix E a := by
    funext s
    have e₁ := Matrix.mul_nonsing_inv (1 : Frame E) (by rw [Matrix.det_one]; exact isUnit_one)
    rw [Matrix.one_mul] at e₁
    rw [e₁, Matrix.one_mul]
  unfold manyJetPoint
  rw [e]

#print axioms finalJetMatrix_mulVec_many
#print axioms manyWordPoint_identity
end
end Q484.Signed.Direct


