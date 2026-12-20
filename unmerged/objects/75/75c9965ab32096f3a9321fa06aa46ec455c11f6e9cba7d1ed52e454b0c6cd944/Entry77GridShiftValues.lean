import Q484.Katz.Entry77GridShift
import Q484.Katz.Entry77JetPoint
import Q484.HeightComplex.PointManyGrid
namespace Q484.Katz
open Q484.JointCrystal Q484.Height.ComplexFactor Q484.Mixed Q484.Height.MarkedProjection
open Q484.CrystalFull Q484.FourierCut
noncomputable section
set_option maxHeartbeats 1800000
variable {d N : ℕ} [NeZero N] (h : Fin d ≃ Letter Unit)
    {T F : Type} [Field F] (left right : Fin 2 → ((Fin 2 → ZMod N) ≃ T))

def entry77GridArg (x : Multiplicative (Fin (d+1) → ZMod N)) : Fin (d+1) → ℂ :=
  fun j => (Q484.FourierCut.gridPoint (residuePoint x.toAdd) j : ℂ)

theorem entry77GridShiftValues (U : Frame ℂ) (V V' : Unit → Frame ℂ)
    (τ : F →+* ℂ) (v v' : Values (F:=F) Entry77Labels)
    (E E' : Entry77Axes → EllipticChart Entry77Labels)
    (he : ∀ j, E (none,j) = E' (none,j))
    (x : Multiplicative (Fin (d+1) → ZMod N))
    (g : GridManyValues τ v (periodForms (manyPairIndex h) (manyPairPeriod h U V)
      (fun _ => false)) E (entry77GridArg x))
    (g' : GridManyValues τ v' (periodForms (manyPairIndex h) (manyPairPeriod h U V')
      (fun _ => false)) E' (entry77GridArg (entry77GridShift h left right x))) :
    v.X = v'.X ∧ ∀ j, v.W (none,j) = v'.W (none,j) ∧
      v.W' (none,j) = v'.W' (none,j) ∧ v.B (none,j) = v'.B (none,j) := by
  let y := entry77GridShift h left right x
  have ht := entry77GridShift_spec h left right x
  have h₀ : x.toAdd 0 = y.toAdd 0 := ht.1.symm
  have a := entry77FullForms h U V (entry77GridArg x)
  have b := entry77FullForms h U V' (entry77GridArg y)
  constructor
  · apply τ.injective
    rw [g.scalar,g'.scalar]
    exact a.1.trans ((show entry77GridArg x 0 = entry77GridArg y 0 by
      simp only [entry77GridArg,Q484.FourierCut.gridPoint,residuePoint,h₀]).trans b.1.symm)
  intro j
  have hr (r : Fin 2) :
      manyPairRow h U V (none,j) r (entry77GridArg x ∘ Fin.succ) =
        manyPairRow h U V' (none,j) r (entry77GridArg y ∘ Fin.succ) := by
    simp only [manyPairRow,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,Function.comp_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    have heq : x.toAdd (h.symm (none,l,j)).succ = y.toAdd (h.symm (none,l,j)).succ :=
      (congrFun (ht.2.1 j) l).symm
    simp [entry77GridArg,Q484.FourierCut.gridPoint,residuePoint,heq]
  have hz := (a.2.1 (none,j)).trans ((hr 0).trans (b.2.1 (none,j)).symm)
  have hT := (a.2.2.1 (none,j)).trans ((hr 1).trans (b.2.2.1 (none,j)).symm)
  refine ⟨τ.injective ?_,τ.injective ?_,τ.injective ?_⟩
  all_goals
    simp only [g.wp,g'.wp,g.wp',g'.wp',g.second,g'.second,FrameForms.manyValues,
      manyEllipticValues,he,hz,hT,y]
#print axioms entry77GridShiftValues
end
end Q484.Katz
