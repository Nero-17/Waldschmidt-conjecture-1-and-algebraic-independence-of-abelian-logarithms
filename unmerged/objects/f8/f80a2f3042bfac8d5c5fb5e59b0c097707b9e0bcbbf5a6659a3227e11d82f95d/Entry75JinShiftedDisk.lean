import Q484.HeightFull.ChosenJinOuterDeep
import Q484.HeightFull.ChosenJinBaseParams
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.HeightDisk Q484.HeightGrid Q484.Crystal WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true
variable {K F L I A G V : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    [DecidableEq F] [NontriviallyNormedField L] [CharZero L] [Algebra K L]
    [IsUltrametricDist L] [CompleteSpace L] [AddCommGroup G] [AddCommGroup V]

theorem entry75JinShiftedDisk (M : WeierstrassCurve K) [M.IsElliptic]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (P : I → (markedShort (M.c₄/12) (M.c₆/216)).Point) (n : ℕ)
    (frame : chosenJinFixedFrame L M p P n) (τ : A → F →ₐ[K] L)
    (π : I → G →+ V) (R : G) :
    let J := markedShort (M.c₄/12) (M.c₆/216)
    letI := entry75ShortElliptic M
    ∀ [(J.baseChange F).IsElliptic] (φ : V →+ (J.baseChange F).Point)
    (_ : ∀ i, φ (π i R) = weierstrassBasePoint J F ((n:ℤ) • P i))
    (E : A → WeierstrassCurve L) [∀ v, (E v).IsElliptic]
    (_ : ∀ v, E v = (M.map (algebraMap K F)).map (τ v).toRingHom)
    (s4 : ∀ v, τ v (J.baseChange F).a₄ = -(E v).c₄/48)
    (s6 : ∀ v, τ v (J.baseChange F).a₆ = -(E v).c₆/864),
    let inc := fun v => (rankArchDiskLong (J.baseChange F) (τ v).toRingHom (E v)
      (map_zero (algebraMap K F)) (map_zero (algebraMap K F)) (map_zero (algebraMap K F))
      (s4 v) (s6 v)).comp φ
    ∃ W T : PowerSeries L, ∃ pt : I → L, ∃ H : ∀ v, AddSubgroup (E v).toAffine.Point,
    ∃ param : ∀ v, parameterDisk p L ≃+ H v,
    (∀ v, LongWEquation (E v) W) ∧
    (∀ v, PowerSeries.derivative (PowerSeries.X*T) = PowerSeries.subst (PowerSeries.X*T) (longField (E v) W)) ∧
    (∀ i, ‖pt i‖ ≤ ((p:ℝ)^6)⁻¹) ∧
    (∀ v (q : parameterDisk p L), (param v q).val = longGroupPoint (E v) W T q.val) ∧
    (∀ v i, inc v (π i R) = longGroupPoint (E v) W T (pt i)) := by
  intro J _ φ base E hE hmap s4 s6
  letI : J.IsElliptic := entry75ShortElliptic M
  have heq : E = fun _ => M.map (algebraMap K L) :=
    funext fun v => (hmap v).trans (chosenJinBaseFieldMap M (τ v))
  subst E
  letI : (M.map (algebraMap K L)).IsElliptic :=
    ⟨by rw [WeierstrassCurve.map_Δ]; exact M.isUnit_Δ.map _⟩
  obtain ⟨W,T,hw,hflow,H,param,he,pt,hpt,hproj⟩ := frame
  intro inc
  refine ⟨W,T,pt,fun _ => H,fun _ => param,fun _ => hw,fun _ => hflow,hpt,fun _ => he,?_⟩
  intro v i
  dsimp only [inc,AddMonoidHom.comp_apply]
  rw [base,natCast_zsmul]
  have h₄ : J.a₄ = -M.c₄/48 := by change -(M.c₄/12)/4 = _; ring
  have h₆ : J.a₆ = -M.c₆/864 := by change -(M.c₆/216)/4 = _; ring
  exact (chosenJinBaseField M (τ v) J rfl rfl rfl h₄ h₆ (n • P i)).trans (hproj i)
#print axioms entry75JinShiftedDisk
end Q484.JointCrystal
