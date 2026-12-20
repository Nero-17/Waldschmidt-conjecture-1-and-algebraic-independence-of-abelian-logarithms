import Q484.Local.CoefficientHeight

namespace Q484.Mixed
open Q484.Local MvPolynomial
open scoped Classical
noncomputable section
variable {D I Ω F V : Type} [Field F] [Fintype D] [Fintype I] [Fintype Ω]

def jetUnswap (U : Matrix (I × D) (I × D) F) :
    Matrix (D × I) (D × I) F := U.submatrix Prod.swap Prod.swap

variable (raw : Ω → Matrix (D × I) (D × I) (MvPolynomial V F))

def jetSupport : Finset (V →₀ ℕ) :=
  Finset.univ.biUnion fun u => Finset.univ.biUnion fun i =>
    Finset.univ.biUnion fun j => (raw u i j).support

def jetScalar (w : Ω × ↥(jetSupport raw)) : Matrix (I × D) (I × D) F :=
  Matrix.of fun i j => (raw w.1 i.swap j.swap).coeff w.2.val

theorem jetScalar_block (h : ∀ u i j, i.2 ≠ j.2 → raw u i j = 0)
    (w : Ω × ↥(jetSupport raw)) (i j : I × D) (hne : i.1 ≠ j.1) :
    jetScalar raw w i j = 0 := by
  rw [jetScalar, Matrix.of_apply, h _ _ _ hne, coeff_zero]

theorem jetScalar_row [NumberField F] {H : ℝ} (i : I)
    (h : jointEnvelope (K := F)
      (fun z => ∃ u k r m, (raw u (k,i) (r,i)).coeff m = z) H) :
    jointEnvelope (K := F)
      (fun z => ∃ w k r, jetScalar raw w (i,k) (i,r) = z) H := by
  obtain ⟨f,a,hf,ha,cf,ca,cc⟩ := h
  refine ⟨f,a,hf,ha,?_,?_,cc⟩
  · rintro v z ⟨w,k,r,hz⟩
    exact cf v z ⟨w.1,k,r,w.2.val,hz⟩
  · rintro v z ⟨w,k,r,hz⟩
    exact ca v z ⟨w.1,k,r,w.2.val,hz⟩

theorem jetScalar_mul (U : Matrix (I × D) (I × D) F) (u : Ω) (i j : D × I)
    (m : V →₀ ℕ) :
    ((raw u).map (fun q => q.coeff m) * jetUnswap U) i j = 0 ∨
      ∃ w, ((raw u).map (fun q => q.coeff m) * jetUnswap U) i j =
        (jetScalar raw w * U) i.swap j.swap := by
  by_cases hm : m ∈ jetSupport raw
  · right
    refine ⟨(u,⟨m,hm⟩), ?_⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Equiv.sum_comp (Equiv.prodComm D I)
      (fun k => jetScalar raw (u,⟨m,hm⟩) i.swap k * U k j.swap)
  · left
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hc : (raw u i k).coeff m = 0 := by
      by_contra hn
      apply hm
      exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _, Finset.mem_biUnion.mpr
        ⟨i,Finset.mem_univ _, Finset.mem_biUnion.mpr
          ⟨k,Finset.mem_univ _,mem_support_iff.mpr hn⟩⟩⟩
    rw [Matrix.map_apply, hc, zero_mul]

theorem jetUnswap_rank [DecidableEq D] [DecidableEq I]
    (U : Matrix (I × D) (I × D) F) :
    (1 - jetUnswap U).rank = (1 - U).rank := by
  have h : 1 - jetUnswap U =
      (1 - U).submatrix (Equiv.prodComm D I) (Equiv.prodComm D I) := by
    ext i j : 1
    simp only [jetUnswap, Matrix.sub_apply, Matrix.submatrix_apply, Matrix.one_apply,
      Equiv.apply_eq_iff_eq]
    rfl
  rw [h, Matrix.rank_submatrix]

end
end Q484.Mixed
