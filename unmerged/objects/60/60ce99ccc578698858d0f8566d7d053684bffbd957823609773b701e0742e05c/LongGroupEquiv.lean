import Q484.HeightDisk.LongGroupAdd
import Q484.HeightDisk.GroupInj
import Q484.HeightDisk.GroupRange
import Q484.HeightDisk.WeierstrassFrame

namespace Q484.HeightDisk
open PowerSeries
open scoped Classical
noncomputable section

def parameterDisk (p : ℕ) (K : Type) [NormedField K] [IsUltrametricDist K] : AddSubgroup K where
  carrier := {q | ‖q‖ ≤ ((p:ℝ)^6)⁻¹}
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  neg_mem' := fun {x} hx => by simpa using (show ‖x‖ ≤ ((p:ℝ)^6)⁻¹ from hx)

variable {K : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
set_option maxHeartbeats 1600000

theorem longGroupEquiv (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (E : WeierstrassCurve K) [E.IsElliptic]
    (h1 : ‖E.a₁‖ ≤ 1) (h2 : ‖E.a₂‖ ≤ 1) (h3 : ‖E.a₃‖ ≤ 1)
    (h4 : ‖E.a₄‖ ≤ 1) (h6 : ‖E.a₆‖ ≤ 1) :
    ∃ W T : PowerSeries K, LongWEquation E W ∧
      derivative (X*T) = PowerSeries.subst (X*T) (longField E W) ∧
      ∃ H : AddSubgroup E.toAffine.Point, ∃ e : parameterDisk p K ≃+ H,
        (∀ q : parameterDisk p K, (e q).val = longGroupPoint E W T q.val) ∧
        ∀ P : E.toAffine.Point, P ∈ H ↔
          P = 0 ∨ ∃ (x y : K) (h : E.toAffine.Nonsingular x y),
            P = .some x y h ∧ (p:ℝ)^12 ≤ ‖x‖ := by
  obtain ⟨W,hw,_⟩ := longW_existsUnique E
  obtain ⟨T,hflow⟩ := formalFlowExists (longField E W)
  let f : parameterDisk p K →+ E.toAffine.Point :=
    { toFun := fun q => longGroupPoint E W T q.val
      map_zero' := longGroupPoint_zero E W T
      map_add' := fun a b => longGroupAdd p E W T h1 h2 h3 h4 h6 hw hflow
        a.val b.val a.property b.property }
  have hinj : Function.Injective f := fun a b h => Subtype.ext
    (longGroupInj p E W T h1 h2 h3 h4 h6 hw hflow a.val b.val a.property b.property h)
  have hbij : Function.Bijective f.rangeRestrict := by
    constructor
    · intro a b h
      exact hinj (congrArg Subtype.val h)
    · rintro ⟨P,q,hq⟩
      exact ⟨q,Subtype.ext hq⟩
  refine ⟨W,T,hw,hflow,f.range,AddEquiv.ofBijective f.rangeRestrict hbij,fun _ => rfl,?_⟩
  intro P
  rw [← groupRange p E W T h1 h2 h3 h4 h6 hw hflow P]
  constructor
  · rintro ⟨q,h⟩
    exact ⟨q.val,q.property,h⟩
  · rintro ⟨q,hq,h⟩
    exact ⟨⟨q,hq⟩,h⟩

#print axioms longGroupEquiv
end
end Q484.HeightDisk


