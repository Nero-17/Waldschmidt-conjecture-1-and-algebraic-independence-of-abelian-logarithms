import Q484.JointCrystal.ManyActualEntryPoint
import Q484.JointCrystal.ManyArithmeticPolynomial
import Q484.JointCrystal.ManyArithmeticScalar

namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Matrix
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {I K V : Type} [Fintype I] [DecidableEq I] [Field K] [NumberField K]
    {d D : ℕ} (h : Fin d ≃ Letter I) (lift : Option (Letter I) → V)
    (r : ℕ) (p : MvPolynomial (Empty ⊕ Slots I) ℚ) (a y : ManyNode I D)

def manyDirectionPolynomial (K : Type) [Field K] (i : Fin (2*r) → Fin d) :
    MvPolynomial V K :=
  rename lift (manyWordPolynomial K r (h ∘ i))

def manyDirectionPoint (p : MvPolynomial (Empty ⊕ Slots I) ℚ) (a y : ManyNode I D) :=
  manyWordPoint (manyNodeMatrix ℚ y) a (manyGridValueOver ℚ p y) (manyGridValueOver ℚ p a)

theorem manyDirectionPoint_cast (j : Option (Letter I)) :
    algebraMap ℚ ℂ (manyDirectionPoint p a y j) =
    manyWordPoint (manyNodeMatrix ℂ y) a (manyGridValue p y) (manyGridValue p a) j := by
  have he : (fun s => (manyNodeMatrix ℚ y s).map (algebraMap ℚ ℂ)) = manyNodeMatrix ℂ y := by
    ext s i j
    have hq : (manyNodeBlock y (some s) i j : ℚ) = manyNodeMatrix ℚ y s i j :=
      manyNodeBlock_cast y (some s) i j
    rw [Matrix.map_apply, ← hq, map_intCast]
    exact manyNodeBlock_cast y (some s) i j
  unfold manyDirectionPoint manyGridValue
  rw [manyWordPoint_map, he, manyGridValueOver_cast, manyGridValueOver_cast]

theorem manyPhysicalDirection_eq (x : V → K)
    (hx : ∀ j, x (lift j) = algebraMap ℚ K (manyDirectionPoint p a y j))
    (ψ : K →+* ℂ) :
    (fun i => ψ (eval x (manyDirectionPolynomial h lift r K i))) =
      fun i => polyH (2*r) (tensorPower (2*r)) (manyJetBlock (manyNodeMatrix ℂ y))
        (manyJetBlock (manyNodeMatrix ℂ a)) (manyDirection I ℂ)
        (manyGridValue p y) (manyGridValue p a) (h ∘ i) := by
  have hx' (j) : ψ ((x ∘ lift) j) =
      manyWordPoint (manyNodeMatrix ℂ y) a (manyGridValue p y) (manyGridValue p a) j := by
    rw [Function.comp_apply,hx,← manyDirectionPoint_cast]
    simp
  funext i
  have he := manyWordPolynomial_eval (RingHom.id K) ψ (manyNodeMatrix ℂ y) a
    (manyGridValue p y) (manyGridValue p a) (manyNodeMatrix_det ℂ y) (x ∘ lift) hx' (h ∘ i : Words I r)
  rw [manyDirectionPolynomial,eval_rename]
  rw [MvPolynomial.map_id] at he
  exact he

theorem manyPhysicalDirection_tensor (x : V → K)
    (hx : ∀ j, x (lift j) = algebraMap ℚ K (manyDirectionPoint p a y j))
    (ψ : K →+* ℂ) (U : Frame ℂ) :
    tensorCLM (2*r) (manyPeriodBlock I U * manyJetBlock (manyNodeMatrix ℂ y))
      (fun w => ψ (eval x (manyDirectionPolynomial h lift r K (h.symm ∘ w)))) =
      manyPhysicalJet r U (manyGridValue p) a y := by
  unfold manyPhysicalJet
  congr 1
  funext w
  simpa only [← Function.comp_assoc,Equiv.self_comp_symm,Function.id_comp] using
    congrFun (manyPhysicalDirection_eq h lift r p a y x hx ψ) (h.symm ∘ w)

theorem manyDirectionPolynomial_true {E : Type} [Field E] (τ : K →+* E) (z : V → E)
    (hz : z (lift none) = 0) (i : Fin (2*r) → Fin d) :
    eval z (MvPolynomial.map τ (manyDirectionPolynomial h lift r K i)) =
      τ (pureCoordinates (2*r) (manyDirection I K ∘ h) i) := by
  simp [manyDirectionPolynomial,manyWordPolynomial,hz,pureCoordinates,Function.comp_def]

theorem manyDirectionPoint_zero_iff (ha : manyGridValue p a ≠ 0) :
    manyDirectionPoint p a y none = 0 ↔ manyGridValue p y = 0 := by
  rw [← (algebraMap ℚ ℂ).injective.eq_iff, map_zero, manyDirectionPoint_cast]
  simp [manyWordPoint,ha]

#print axioms manyPhysicalDirection_eq
#print axioms manyPhysicalDirection_tensor
#print axioms manyDirectionPolynomial_true
#print axioms manyDirectionPoint_zero_iff
end
end Q484.JointCrystal
