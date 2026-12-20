import Q484.Signed.CMPolynomial

namespace Q484.Signed
open Matrix
open scoped Matrix

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def cmParameterPull22 (n l m c : K) : K := (l*m + l^2*c)/n

theorem cmParameterPull22_comp {n l m N a b : K}
    (hn : n ≠ 0) (hN : N ≠ 0) (ha : a ≠ 0) (c : K) :
    cmParameterPull22 n l m (cmParameterPull22 N a b c) =
      cmParameterPull22 (n*N) (l*a) (N/a*m + b*l) c := by
  unfold cmParameterPull22
  field_simp
  <;> ring

theorem cmParameterPull22_injective {n l : K} (hn : n ≠ 0) (hl : l ≠ 0) (m : K) :
    Function.Injective (cmParameterPull22 n l m) := by
  intro c d h
  unfold cmParameterPull22 at h
  have h' := congrArg (fun z : K => z * n) h
  simp only [div_mul_cancel₀ _ hn] at h'
  exact mul_left_cancel₀ (pow_ne_zero 2 hl) (add_left_cancel h')

theorem cmFormValue_pull22 {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (C : Matrix ι κ K) {n l m : K} (hn : n ≠ 0) (c : K)
    (q q' : ι → L) (H H' : Sym2 ι → L)
    (hq : ∀ i, q' i = algebraMap K L l * q i)
    (hH : ∀ i j, H' s(i,j) = algebraMap K L n * H s(i,j) +
      algebraMap K L (l*m) * (q i * q j)) :
    cmFormValue C c q' H' = algebraMap K L n ^ Fintype.card κ *
      cmFormValue C (cmParameterPull22 n l m c) q H := by
  have hmat : (Matrix.of fun i j =>
      H' s(i,j) + algebraMap K L c * (q' i * q' j)) =
      algebraMap K L n • (Matrix.of fun i j =>
        H s(i,j) + algebraMap K L (cmParameterPull22 n l m c) * (q i * q j)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hH, hq,
      cmParameterPull22, map_div₀, map_add, map_mul, map_pow]
    have hn' : algebraMap K L n ≠ 0 := (map_ne_zero_iff (algebraMap K L) (algebraMap K L).injective).mpr hn
    field_simp
    <;> ring
  unfold cmFormValue
  rw [hmat, Matrix.mul_smul, Matrix.smul_mul, Matrix.det_smul]

#print axioms cmParameterPull22_comp
#print axioms cmParameterPull22_injective
#print axioms cmFormValue_pull22
end Q484.Signed


