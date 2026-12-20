import Q484.SignedDirection.SpecialAC22
import Q484.Signed.Matrix

namespace Q484.Signed
open Matrix
open scoped Matrix
set_option maxHeartbeats 1200000

theorem specialACVector32 {L W : Type} [Field L] [CharZero L] [AddCommGroup W] [Module L W]
    {p : ℕ} [Fact p.Prime] (ap : ℤ) (φ : ℤ_[p] →+* L)
    (Sha : Type) (c tors : ℕ) (logarithm : L) (r : ℕ)
    (coord : W ≃ₗ[L] (Fin 2 → L)) (F : Module.End L W) (ω reg : W)
    (hω : coord ω = ![1,0]) (hF : coord (F ω) = ![0,1])
    (hrel : F (F ω) = ((ap : L)/(p : L)) • F ω - (1/(p : L)) • ω)
    (series : ℕ → W) (v : Fin 2 → L)
    (basis : series r = v 0 • (-F (F ω)) + v 1 • ((p : L) • F (F (F ω))))
    (ac : ∃ u : ℤ_[p]ˣ, ∀ i : Fin 2, v i =
      (φ (u : ℤ_[p]) * bsdScalar Sha c tors logarithm r) *
        (signedMatrix (p : L) (ap : L) *ᵥ coord reg) i) :
    ∃ u : ℤ_[p]ˣ, series r = (φ (u : ℤ_[p]) * bsdScalar Sha c tors logarithm r) •
      (((1-F)^2 : Module.End L W) reg) := by
  obtain ⟨u,hu⟩ := ac
  refine ⟨u,?_⟩
  have hp : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let A : Matrix (Fin 2) (Fin 2) L := !![0, -(1 / (p : L)); 1, (ap : L) / p]
  let D : Matrix (Fin 2) (Fin 2) L := !![-1,0;0,(p : L)]
  have expand (x : W) : x = coord x 0 • ω + coord x 1 • F ω := by
    apply coord.injective
    rw [map_add,map_smul,map_smul,hω,hF]
    ext i
    fin_cases i <;> simp
  have act (x : W) : coord (F x) = A *ᵥ coord x := by
    calc
      _ = coord (F (coord x 0 • ω + coord x 1 • F ω)) :=
        congrArg (fun y => coord (F y)) (expand x)
      _ = _ := by
        rw [map_add,map_smul,map_smul,hrel,map_add,map_smul,map_smul,map_sub,
          map_smul,map_smul,hω,hF]
        ext i
        fin_cases i <;> simp [A,mulVec,dotProduct,Fin.sum_univ_two] <;> ring
  have subtract (x : W) : coord (((1-F) : Module.End L W) x) = (1-A) *ᵥ coord x := by
    rw [LinearMap.sub_apply,Module.End.one_apply,map_sub,act,Matrix.sub_mulVec,Matrix.one_mulVec]
  have signed : series r = F (F (coord.symm (D *ᵥ v))) := by
    have diag : coord.symm (D *ᵥ v) = (-v 0) • ω + ((p : L) * v 1) • F ω := by
      apply coord.injective
      rw [LinearEquiv.apply_symm_apply,map_add,map_smul,map_smul,hω,hF]
      ext i
      fin_cases i <;> simp [D,mulVec,dotProduct,Fin.sum_univ_two]
    rw [basis,diag,map_add,map_smul,map_smul,map_add,map_smul,map_smul,
      neg_smul,smul_neg,mul_comm (p : L) (v 1),mul_smul]
  have changeBasis : A ^ 2 * D * signedMatrix (p : L) (ap : L) = (1-A)^2 :=
    signedChange _ _ hp
  have hv : v = (φ (u : ℤ_[p]) * bsdScalar Sha c tors logarithm r) •
      (signedMatrix (p : L) (ap : L) *ᵥ coord reg) := funext hu
  apply coord.injective
  rw [signed,act,act,LinearEquiv.apply_symm_apply,hv,map_smul,pow_two,
    Module.End.mul_apply,subtract,subtract]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  rw [← mul_assoc A A, ← pow_two, ← mul_assoc, changeBasis, pow_two]

#print axioms specialACVector32
end Q484.Signed
