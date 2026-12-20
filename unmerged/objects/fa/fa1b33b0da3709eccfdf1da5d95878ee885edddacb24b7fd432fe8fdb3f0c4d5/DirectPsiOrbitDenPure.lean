import Q484.SingleCrystal.ChainNodeArchGridsEmbed
import Q484.SingleCrystal.ChainVectorSection
namespace Q484.JointCrystal.ManyNodeVectorModel
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.HeightGrid WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    (M : ManyNodeVectorModel K) {g₂ : K} (D : MarkedArchClassical M.E M.e M.s M.c g₂)

variable {F : Type} [Field F] [NumberField F] [Algebra K F]
    (g₃ : K) (φ : M.A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective φ)
    (compat : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2, pivotRatios M.e 2 z hy = ![x,y,1])
    (deg : M.E.degree = 1) (τ : F →ₐ[K] ℂ)

open Q484.Height.SigmaPeriods
set_option synthInstance.maxSize 8192
variable {N : ℕ} [NeZero N] (β : killedBy N (M.A.pointsOver F) ≃+ ZMod N × ZMod N)
theorem pure_add (P Q : killedBy N (M.A.pointsOver F)) :
    M.pure β (P + Q).val = M.pure β P.val + M.pure β Q.val := by
  unfold pure
  rw [dif_pos (show N • (P+Q).val = 0 from (P+Q).property),
      dif_pos (show N • P.val = 0 from P.property),dif_pos (show N • Q.val = 0 from Q.property)]
  exact congrArg Subtype.val (map_add ((markedVectorBasis M.E M.e F β).symm.toAddMonoidHom.comp
    β.toAddMonoidHom) P Q)

include D inj compat deg in
theorem pureExp (P : killedBy N (M.A.pointsOver F)) (hp : P ≠ 0)
    (z : ℂ) (hz : D.projC z = restrictPoints M.A.variety (changeArrow τ) P.val) :
    D.S z ≠ 0 ∧
    τ (gridAffineX (markedShort g₂ g₃) (φ P.val)) = D.X z ∧
    τ (gridAffineY (markedShort g₂ g₃) (φ P.val)) = D.Y z ∧
    D.expV (z,τ (M.value (M.pure β P.val)) + D.ζ z) =
      restrictPoints M.E.total (changeArrow τ) (M.pure β P.val) := by
  have np : P.val ≠ 0 := fun h => hp (Subtype.ext h)
  let A := M.archEmbed D g₃ φ inj compat deg τ
  have hn : D.projC z ≠ 0 := by
    rw [hz]
    exact (map_ne_zero_iff _ A.inj).mpr np
  have hpure : M.E.project _ (M.pure β P.val) = P.val := by
    unfold pure
    rw [dif_pos (show N • P.val = 0 from P.property)]
    exact (manyNodeVectorPure M.E M.e β P).1
  have hread := A.readV (M.pure β P.val) (by rw [hpure]; exact np)
  rw [hpure] at hread
  obtain ⟨hx,hy⟩ := markedArchAffineXY (A:=M.A) M.e g₂ g₃ φ inj compat τ D.projC D.X D.Y D.chart P.val z hz np
  refine ⟨mt (D.hz z).mp hn,?_,?_,?_⟩
  · exact (show gridAffineX (markedShort g₂ g₃) (φ P.val) = markedX (φ P.val) by cases φ P.val <;> rfl).symm ▸ hx
  · exact (show gridAffineY (markedShort g₂ g₃) (φ P.val) = markedY (φ P.val) by cases φ P.val <;> rfl).symm ▸ hy
  · rw [D.ch z _ hn,hz]
    exact hread

include D inj compat deg τ in
theorem pureSlope (P Q : killedBy N (M.A.pointsOver F)) (hp : P ≠ 0) (hq : Q ≠ 0) (hpq : P+Q ≠ 0)
    (hne : gridAffineX (markedShort g₂ g₃) (φ P.val) ≠ gridAffineX (markedShort g₂ g₃) (φ Q.val)) :
    M.value (M.pure β P.val) + M.value (M.pure β Q.val) - M.value (M.pure β (P+Q).val) =
      (gridAffineY (markedShort g₂ g₃) (φ P.val) - gridAffineY (markedShort g₂ g₃) (φ Q.val)) /
      (2 * (gridAffineX (markedShort g₂ g₃) (φ P.val) - gridAffineX (markedShort g₂ g₃) (φ Q.val))) := by
  obtain ⟨u,hu⟩ := D.onto (restrictPoints M.A.variety (changeArrow τ) P.val)
  obtain ⟨v,hv⟩ := D.onto (restrictPoints M.A.variety (changeArrow τ) Q.val)
  obtain ⟨su,xu,yu,eu⟩ := M.pureExp D g₃ φ inj compat deg τ β P hp u hu
  obtain ⟨sv,xv,yv,ev⟩ := M.pureExp D g₃ φ inj compat deg τ β Q hq v hv
  obtain ⟨suv,_,_,euv⟩ := M.pureExp D g₃ φ inj compat deg τ β (P+Q) hpq (u+v)
    (by rw [map_add,hu,hv,AddSubgroup.coe_add,map_add])
  have diff : D.X u ≠ D.X v := by rw [← xu,← xv]; exact τ.injective.ne hne
  have h := D.disc.cross trivial trivial su sv suv
  have e := congrArg₂ (· + ·) eu ev
  rw [← map_add,← map_add,← M.pure_add β P Q,← euv] at e
  have zero := (map_sub D.expV _ _).trans (sub_eq_zero.mpr e)
  simp only [Prod.mk_add_mk,Prod.mk_sub_mk,sub_self] at zero
  have z := D.vertical _ zero
  change τ.toRingHom _ = D.X u at xu
  change τ.toRingHom _ = D.X v at xv
  change τ.toRingHom _ = D.Y u at yu
  change τ.toRingHom _ = D.Y v at yv
  apply τ.injective
  rw [map_sub,map_add,map_div₀,map_sub,map_mul,map_ofNat,map_sub,xu,xv,yu,yv]
  rw [← h,mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) (sub_ne_zero.mpr diff))]
  linear_combination z
#print axioms pureSlope
end
end Q484.JointCrystal.ManyNodeVectorModel

