import Q484.Crystal.ExceptionBettiChange
import Q484.JointCrystal.CMReferenceHodge

namespace Q484.Crystal
open Q484.JointCrystal
variable (k : Type) {K ι : Type} [Field k] [Field K] [Algebra k K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

private theorem transferBettiHodgeLine (C D Y : M₂) (c : K) (hc : c ≠ 0)
    (hy : ∀ i j, Y i j ∈ Set.range (algebraMap k K)) (he : Y * C = c • D)
    (hl : cmHodgeLine k C) : cmHodgeLine k D := by
  obtain ⟨t,a,ht,ha⟩ := hl
  have hy' : ∀ i j, ∃ y : k, algebraMap k K y = Y i j := hy
  choose y ey using hy'
  refine ⟨t / c, fun i => ∑ j, y i j * a j, div_ne_zero ht hc, ?_⟩
  intro i
  have h := congrArg (fun Z : M₂ => Z i 0) he
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, ha] at h
  apply mul_left_cancel₀ hc
  rw [← h, ← mul_assoc, mul_div_cancel₀ _ hc, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, ey]
  ring

/-- Projective descent of the Hodge line is independent of the
algebraic realization of the full quaternion action. -/
theorem exceptionLineChange
    (A U V : ι → M₂) (spanA : Submodule.span K (Set.range A) = ⊤)
    (C D : M₂) (hc : C.det ≠ 0) (hd : D.det ≠ 0)
    (hu : ∀ d i j, U d i j ∈ Set.range (algebraMap k K))
    (hv : ∀ d i j, V d i j ∈ Set.range (algebraMap k K))
    (hC : ∀ d, C * A d = U d * C) (hD : ∀ d, D * A d = V d * D) :
    cmHodgeLine k C ↔ cmHodgeLine k D := by
  constructor
  · obtain ⟨c,cn,Y,_,hy,he⟩ := exceptionBettiChange k A U V spanA C D hc hd hu hv hC hD
    exact transferBettiHodgeLine k C D Y c cn hy he
  · obtain ⟨c,cn,Y,_,hy,he⟩ := exceptionBettiChange k A V U spanA D C hd hc hv hu hD hC
    exact transferBettiHodgeLine k D C Y c cn hy he

#print axioms exceptionLineChange
end Q484.Crystal
