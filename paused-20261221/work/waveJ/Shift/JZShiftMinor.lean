import JYShiftHeight
import JQShiftMinorPlace

namespace Q484.Main
open Finset
open scoped Classical
variable {K I J T : Type} [Field K] [Fintype I] [DecidableEq I]

theorem jz_minor_det (M R : Matrix I I K) (h : M * R = 1) :
    M.det ≠ 0 := by
  have he : M.det * R.det = 1 := by rw [← Matrix.det_mul, h, Matrix.det_one]
  intro hm
  rw [hm, zero_mul] at he
  exact zero_ne_one he

theorem jz_minor_of_basis (M : Matrix I J K) (e : I ↪ J)
    (b : Module.Basis I K (I → K)) (hb : ∀ j i, b j i = M i (e j)) :
    (M.submatrix id e).det ≠ 0 := by
  let R : Matrix I I K := Matrix.of fun i j => b.repr (fun k => if k = j then 1 else 0) i
  apply jz_minor_det _ R
  ext i j
  have h := congrFun (b.sum_repr (fun k => if k = j then 1 else 0)) i
  rw [Matrix.mul_apply, Matrix.one_apply]
  simpa only [R, Matrix.of_apply, Matrix.submatrix_apply, id_eq, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, hb, mul_comm] using h

theorem jz_minor_inverse_height {Row W : Type} [Fintype W] (L g : ℕ)
    (s : Fin L → Row) (M : (Fin L → Row) → Finset (Fin L) → Matrix I J K)
    (e : Finset (Fin L) → I ↪ J)
    (basis : ∀ t ∈ (univ : Finset (Fin L)).powersetCard (g+1),
      ∃ b : Module.Basis I K (I → K), ∀ j i, b j i = M s t i (e t j))
    (ab : W → K →*₀ ℝ) (weight : W → ℝ) (hw : ∀ w, 0 ≤ weight w)
    (C : ℝ) (hC : 0 ≤ C)
    (pf : ∀ d : K, d ≠ 0 → ∑ w, weight w * Real.log (ab w d) = 0)
    (each : ∀ t ∈ (univ : Finset (Fin L)).powersetCard (g+1),
      (∑ w, weight w * max 0 (Real.log (ab w ((M s t).submatrix id (e t)).det))) ≤ C) :
    (∑ w, weight w * max 0 (Real.log (ab w
      (∏ t : ↥((univ : Finset (Fin L)).powersetCard (g+1)),
        ((M s t.val).submatrix id (e t.val)).det⁻¹)))) ≤
      (L.choose (g+1) : ℝ) * C ∧
    (L.choose (g+1) : ℝ) * C ≤ (L : ℝ) ^ (g+1) * C := by
  have hn : ∀ t ∈ (univ : Finset (Fin L)).powersetCard (g+1),
      ((M s t).submatrix id (e t)).det ≠ 0 := by
    intro t ht
    obtain ⟨b, hb⟩ := basis t ht
    exact jz_minor_of_basis (M s t) (e t) b hb
  exact shift_inverse_den_height L g (fun r t => ((M r t).submatrix id (e t)).det)
    s hn ab weight hw C hC (fun t ht => pf _ (hn t ht)) each

theorem jz_minor_place {F : Type} [NormedField F] [IsUltrametricDist F]
    (M : Matrix I J F) (e : I ↪ J)
    (b : Module.Basis I F (I → F)) (hb : ∀ j i, b j i = M i (e j))
    (v : I → F) (i : I) (X : F) (d : ℕ) (hx : ‖X‖ = 1) (hv : v i = X ^ d)
    (adjCost detCost : ℝ) (proximity : I → ℝ)
    (ha : ∀ k, ‖(M.submatrix id e).adjugate i k‖ ≤ (2 : ℝ) ^ adjCost)
    (hd : ‖(M.submatrix id e).det⁻¹‖ ≤ (2 : ℝ) ^ detCost)
    (he : ∀ k, ‖∑ j, M k (e j) * v j‖ ≤ (2 : ℝ) ^ (-proximity k)) :
    ∃ k, proximity k ≤ adjCost + detCost :=
  shift_minor_place (M.submatrix id e) (jz_minor_of_basis M e b hb)
    v i X d hx hv adjCost detCost proximity ha hd he
end Q484.Main
#print axioms Q484.Main.jz_minor_inverse_height
#print axioms Q484.Main.jz_minor_place
