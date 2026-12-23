import Q484.Unnumbered20.OrdinaryRows
import Mathlib.LinearAlgebra.Eigenspace.Basic

namespace Q484.Unnumbered
open Matrix
variable {K : Type*} [Field K]

private theorem u24RowCoordinates (R : Matrix (Fin 2) (Fin 2) K) (hR : IsUnit R)
    (v : Fin 2 → K) : (v ᵥ* R⁻¹) ᵥ* R = v := by
  rw [vecMul_vecMul,nonsing_inv_mul R ((Matrix.isUnit_iff_isUnit_det R).mp hR),vecMul_one]

/-- U24_Lines calls this on the transported rows at the Frobenius line
identification in U24, TeX 4944–4947. The geometric specialization must
supply the two units, the distinct eigenvalues and both matrix identities
for the same Frobenius power. No weighted nonvanishing is needed here. -/
theorem u24EigenlineSpan (R₀ Bp C F : Matrix (Fin 2) (Fin 2) K)
    (basis : IsUnit R₀) (period : IsUnit Bp)
    (a : Fin 2 → K) (distinct : Function.Injective a)
    (cm : R₀ * C = diagonal a * R₀) (transport : C * Bp = Bp * F) :
    let R := R₀ * Bp
    let E := fun i => Module.End.eigenspace F.vecMulLinear (a i)
    (∀ i, E i = Submodule.span K {R i}) ∧
    (∀ i (v : Fin 2 → K), v ᵥ* F = a i • v ↔ ∃ c : K, v = c • R i) ∧
    E 0 ⊓ E 1 = ⊥ ∧ E 0 ⊔ E 1 = ⊤ ∧
    Submodule.span K {R 0} ⊓ Submodule.span K {R 1} = ⊥ ∧
    Submodule.span K {R 0} ⊔ Submodule.span K {R 1} = ⊤ := by
  intro R E
  have hR : IsUnit R := basis.mul period
  have diag : R * F = diagonal a * R := by
    unfold R
    rw [Matrix.mul_assoc,← transport,← Matrix.mul_assoc,cm,Matrix.mul_assoc]
  have row (i : Fin 2) : R i ᵥ* F = a i • R i := by
    funext j
    change (R * F) i j = a i * R i j
    rw [diag,diagonal_mul]
  have classify (i : Fin 2) (v : Fin 2 → K) :
      v ᵥ* F = a i • v ↔ ∃ c : K, v = c • R i := by
    constructor
    · intro hv
      let y := v ᵥ* R⁻¹
      have hy : y ᵥ* R = v := u24RowCoordinates R hR v
      have hd : y ᵥ* diagonal a = a i • y := by
        apply vecMul_injective_of_isUnit hR
        change (y ᵥ* diagonal a) ᵥ* R = (a i • y) ᵥ* R
        rw [vecMul_vecMul,← diag,← vecMul_vecMul,smul_vecMul,hy,hv]
      refine ⟨y i,hy.symm.trans ?_⟩
      funext j
      change (∑ k, y k * R k j) = y i * R i j
      apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
      intro k _ hki
      have zero : y k = 0 := by
        by_contra hn
        apply hki
        apply distinct
        apply mul_left_cancel₀ hn
        simpa [vecMul_diagonal,mul_comm] using congrFun hd k
      rw [zero,zero_mul]
    · rintro ⟨c,rfl⟩
      rw [smul_vecMul,row,smul_comm]
  have line (i : Fin 2) : E i = Submodule.span K {R i} := by
    ext v
    change v ∈ Module.End.eigenspace F.vecMulLinear (a i) ↔ _
    rw [Module.End.mem_eigenspace_iff,Matrix.vecMulLinear_apply,classify,
      Submodule.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  have meet : E 0 ⊓ E 1 = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    have h₀ : v ᵥ* F = a 0 • v := Module.End.mem_eigenspace_iff.mp hv.1
    have h₁ : v ᵥ* F = a 1 • v := Module.End.mem_eigenspace_iff.mp hv.2
    have h : (a 0 - a 1) • v = 0 := by rw [sub_smul,← h₀,← h₁,sub_self]
    change v = 0
    exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (distinct.ne (by decide)))
  have join : E 0 ⊔ E 1 = ⊤ := by
    rw [line,line]
    apply top_unique
    intro v _
    let y := v ᵥ* R⁻¹
    have hy : y ᵥ* R = v := u24RowCoordinates R hR v
    refine Submodule.mem_sup.mpr ⟨y 0 • R 0,Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,
      y 1 • R 1,Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,?_⟩
    refine Eq.trans ?_ hy
    funext j
    change y 0 * R 0 j + y 1 * R 1 j = ∑ k, y k * R k j
    exact (Fin.sum_univ_two (fun k => y k * R k j)).symm
  exact ⟨line,classify,meet,join,by rw [← line,← line,meet],by rw [← line,← line,join]⟩

#print axioms u24EigenlineSpan
end Q484.Unnumbered
