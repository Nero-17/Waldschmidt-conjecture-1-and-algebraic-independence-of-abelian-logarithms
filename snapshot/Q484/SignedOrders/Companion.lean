import Q484.Signed.CrystalScale

namespace Q484.Signed
open Module Q484.Crystal
noncomputable section
variable {L W : Type*} [Field L] [AddCommGroup W] [Module L W]

private theorem signed_column (s : Basis (Fin 2) L W) (F : Module.End L W) (i : Fin 2) :
    F (s i) = LinearMap.toMatrix s s F 0 i • s 0 + LinearMap.toMatrix s s F 1 i • s 1 := by
  simpa only [Fin.sum_univ_two, LinearMap.toMatrix_apply] using (s.sum_repr (F (s i))).symm

theorem signed_companion_rel (K : Type*) [Field K] [Algebra K L]
    (s : Basis (Fin 2) L W) (F : Module.End L W) {p : ℕ} {a : ℤ}
    (ht : (LinearMap.toMatrix s s F).trace = (a : L) / (p : L))
    (hd : (LinearMap.toMatrix s s F).det = 1 / (p : L)) :
    F (F (s 0)) = (algebraMap K L (a : K) / algebraMap K L (p : K)) • F (s 0) -
      (1 / algebraMap K L (p : K)) • s 0 := by
  rw [map_intCast, map_natCast, ← ht, ← hd, signed_column s F 0,
    map_add, map_smul, map_smul, signed_column s F 0, signed_column s F 1]
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.det_fin_two]
  module

def signedAlpha (F₀ : Type*) [Field F₀] [Algebra F₀ L]
    (s : Basis (Fin 2) L W) (F : Module.End L W) : matrixField F₀ (LinearMap.toMatrix s s F) :=
  ⟨_, matrixField_entry F₀ (LinearMap.toMatrix s s F) 0 0⟩

def signedBeta (F₀ : Type*) [Field F₀] [Algebra F₀ L]
    (s : Basis (Fin 2) L W) (F : Module.End L W) : matrixField F₀ (LinearMap.toMatrix s s F) :=
  ⟨_, matrixField_entry F₀ (LinearMap.toMatrix s s F) 1 0⟩

theorem signed_companion_change (F₀ : Type*) [Field F₀] [Algebra F₀ L]
    (s : Basis (Fin 2) L W) (F : Module.End L W) :
    let K := ↥(matrixField F₀ (LinearMap.toMatrix s s F))
    F (s 0) = algebraMap K L (signedAlpha F₀ s F) • s 0 +
      algebraMap K L (signedBeta F₀ s F) • s 1 :=
  signed_column s F 0

theorem signed_companion_coord (s : Basis (Fin 2) L W) (F : Module.End L W)
    (hli : LinearIndependent L ![s 0, F (s 0)]) :
    ∃ coord : W ≃ₗ[L] (Fin 2 → L), coord (s 0) = ![1,0] ∧ coord (F (s 0)) = ![0,1] := by
  letI := Module.Finite.of_basis s
  have sp := hli.span_eq_top_of_card_eq_finrank (by simp [Module.finrank_eq_card_basis s])
  let b := Basis.mk hli sp.ge
  refine ⟨b.equivFun, ?_, ?_⟩
  · have h : b 0 = s 0 := by simp [b]
    rw [← h]
    ext i
    rw [Basis.equivFun_self]
    fin_cases i <;> simp [Pi.single_apply]
  · have h : b 1 = F (s 0) := by simp [b]
    rw [← h]
    ext i
    rw [Basis.equivFun_self]
    fin_cases i <;> simp [Pi.single_apply]

def signedCoord (s : Basis (Fin 2) L W) (F : Module.End L W)
    (hli : LinearIndependent L ![s 0, F (s 0)]) : W ≃ₗ[L] (Fin 2 → L) :=
  (signed_companion_coord s F hli).choose

theorem signedCoord_spec (s : Basis (Fin 2) L W) (F : Module.End L W)
    (hli : LinearIndependent L ![s 0, F (s 0)]) :
    signedCoord s F hli (s 0) = ![1,0] ∧ signedCoord s F hli (F (s 0)) = ![0,1] :=
  (signed_companion_coord s F hli).choose_spec

#print axioms signed_companion_rel
#print axioms signed_companion_change
#print axioms signedCoord_spec
end
end Q484.Signed
