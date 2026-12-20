import Q484.HeightFull.RankArchGeneratedIndependent
import Q484.HeightFull.RankStopSectionMarks
namespace Q484.HeightFull
open Q484.Height.SigmaPeriods Q484.Height Q484.Crystal Q484.HeightGrid Q484.Height.MarkedProjection
open Q484.Height.ComplexFactor Q484.Upper Q484.Readout
open scoped Classical
set_option maxHeartbeats 1800000
variable {I K F G V : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K]
    [DecidableEq K] [Field F] [CharZero F] [DecidableEq F] [Algebra K F]
    [AddCommGroup G] [AddCommGroup V] (B : WeierstrassCurve.Affine ℤ)
local notation "J₀" => markedShort (algebraMap ℚ K ((B.c₄ : ℚ)/12)) (algebraMap ℚ K ((B.c₆ : ℚ)/216))
theorem rankArchGeneratedRecoverFree (hB : B.Δ ≠ 0)
    (P : I → (B.map (Int.castRingHom ℚ)).Point) (n₀ : ℕ)
    (ind : LinearIndependent ℤ (fun i => rankFrameImage B hB K (n₀ • P i)))
    (φ : V ≃+ ((J₀).baseChange F).Point) (π₀ : I → G →+ V) (P₀ : G) (b : I → V)
    (rational : ∀ i, φ (b i) = weierstrassBasePoint J₀ F (rankFrameImage B hB K (n₀ • P i)))
    (marked : ∀ i, π₀ i P₀ = b i) :
    (∀ i (m : ℤ), m • π₀ i P₀ = 0 → m = 0) ∧
    (∀ i, φ (b i) ≠ 0) ∧
    (∀ i, φ (π₀ i P₀) ≠ 0) ∧
    (∀ j : PairIndex I, φ (π₀ j.val.1 P₀) + φ (b j.val.2) ≠ 0) ∧
    (∀ i, algebraMap ℚ F (rankStopSectionZ B (fun j => n₀ • P j) i) = (markedX (φ (π₀ i P₀)))⁻¹) ∧
    (∀ i, algebraMap K F (markedY (rankFrameImage B hB K (n₀ • P i))) = markedY (φ (π₀ i P₀))) := by
  let E := weierstrassBasePoint J₀ F
  have inj : Function.Injective E := by
    intro a b e
    apply sub_eq_zero.mp
    have h : E (a-b) = 0 := by rw [map_sub,e,sub_self]
    generalize a-b = c at *
    cases c with
    | zero => rfl
    | some =>
      change WeierstrassCurve.Affine.Point.some _ _ _ = .zero at h
      contradiction
  let points := fun i => rankFrameImage B hB K (n₀ • P i)
  let sur : Function.Surjective (AddMonoidHom.id (J₀).Point) := fun x => ⟨x,rfl⟩
  have eq (i : I) : Function.surjInv sur (points i) = points i := Function.surjInv_eq sur _
  have base (i : I) : π₀ i P₀ = (φ.symm.toAddMonoidHom.comp E) (Function.surjInv sur (points i)) := by
    rw [eq,marked]
    exact (φ.symm_apply_eq.mpr (rational i).symm).symm
  obtain ⟨free,hr,_,pair⟩ := rankArchGeneratedIndependent ind (AddMonoidHom.id _) sur
    (φ.symm.toAddMonoidHom.comp E) (φ.symm.injective.comp inj) φ π₀ P₀ base
  have nz (i : I) : n₀ • P i ≠ 0 := by
    intro e
    apply ind.ne_zero i
    change rankFrameImage B hB K (n₀ • P i) = 0
    rw [e,map_zero]
  refine ⟨free,fun i => by rw [← marked]; exact hr i,hr,?_,?_,?_⟩
  · intro j
    rw [← marked j.val.2,base j.val.2]
    exact pair _ _
  · intro i
    rw [marked,rational]
    have hx (a : ((J₀).baseChange F).Point) : gridAffineX J₀ a = markedX a := by cases a <;> rfl
    rw [← hx]
    exact (rankStopSectionReciprocal (K:=K) (F:=F) B hB (fun i => n₀ • P i) nz i).symm
  · intro i
    rw [marked,rational]
    generalize rankFrameImage B hB K (n₀ • P i) = a
    cases a with
    | zero => exact map_zero _
    | some x y h =>
      change algebraMap K F (2*y) = 2 * algebraMap K F y
      rw [map_mul,map_ofNat]
#print axioms rankArchGeneratedRecoverFree
end Q484.HeightFull
