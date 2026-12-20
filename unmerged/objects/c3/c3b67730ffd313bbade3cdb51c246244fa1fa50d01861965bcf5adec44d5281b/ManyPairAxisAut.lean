import Q484.SingleCrystal.ManyPairTransportMul
import Q484.JointCrystal.ManyPairAxisShift
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Upper
noncomputable section
set_option maxHeartbeats 1500000
variable {S : Type} [Fintype S] [DecidableEq S] {d : ℕ} (h : Fin d ≃ Letter S)
  (N : ℕ) [NeZero N]
  {G : Option S → Type} [∀ i, AddCommGroup (G i)]
  (target ref : ∀ i, (ZMod N × ZMod N) ≃+ G i)

def manyPairAxisAut : CoordinateAut (Letter S) N :=
  let e : (Letter S → ZMod N) ≃ₗ[ZMod N] (Fin d → ZMod N) :=
    { toFun := fun x => x ∘ h
      invFun := fun x => x ∘ h.symm
      left_inv := by intro x; funext j; simp
      right_inv := by intro x; funext j; simp
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  (e.trans (manyPairAxisShift h N target ref)).trans e.symm

theorem manyPairAxisAut_apply (y : Fin d → ZMod N) :
    let δ := manyPairAxisAut h N target ref
    (curveBoxTransport (manyNodeBoxMatrix N h δ).val (manyNodeBoxMatrix N h δ).isUnit).toEquiv y =
      (manyPairAxisPerm h N target ref (Multiplicative.ofAdd y)).toAdd := by
  intro δ
  change (manyNodeBoxMatrix N h δ).val.mulVec y = manyPairAxisShift h N target ref y
  funext j
  rw [Matrix.mulVec,dotProduct]
  have he := Equiv.sum_comp h (fun l => LinearMap.toMatrix' δ.toLinearMap (h j) l *
    (y ∘ h.symm) l)
  refine Eq.trans ?_ (he.trans ?_)
  · simp [manyNodeBoxMatrix]
  · change ((LinearMap.toMatrix' δ.toLinearMap).mulVec (y ∘ h.symm)) (h j) = _
    rw [LinearMap.toMatrix'_mulVec]
    change manyPairAxisShift h N target ref ((y ∘ h.symm) ∘ h) (h.symm (h j)) = _
    simp [Function.comp_def]

theorem manyPairAxisAut_mul (ρ : CoordinateAut (Letter S) N) (y : Fin d → ZMod N) :
    let δ := manyPairAxisAut h N target ref
    (curveBoxTransport (manyNodeBoxMatrix N h (ρ*δ)).val (manyNodeBoxMatrix N h (ρ*δ)).isUnit).toEquiv y =
    (curveBoxTransport (manyNodeBoxMatrix N h ρ).val (manyNodeBoxMatrix N h ρ).isUnit).toEquiv
      (manyPairAxisPerm h N target ref (Multiplicative.ofAdd y)).toAdd := by
  intro δ
  rw [manyPairTransportMul]
  exact congrArg _ (manyPairAxisAut_apply h N target ref y)
#print axioms manyPairAxisAut_mul
end
end Q484.JointCrystal
