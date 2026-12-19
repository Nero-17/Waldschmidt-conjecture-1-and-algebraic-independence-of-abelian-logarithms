import Q484.HeightComplex.VectorChartData

namespace Q484.Height.MarkedProjectionData
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {L F : Type} [Field L] [Field F] [Algebra L F] [CharZero F]
    {A : AbelianVariety L} (E : VectorExtension A) {N : ℕ}
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (s : ∀ i, standardObject A e i ⟶ E.total)

theorem chartLift_torsion (hs : ∀ i, s i ≫ E.projection = standardMap A e i)
    (hN : N ≠ 0) (x : A.pointsOver F) (hx : N • x = 0) :
    N • chartLift E e s N x = 0 := by
  by_cases h : x.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2
  · let T := Over.mk (fieldSpecMap L F)
    let b := sectionValueAt E e s 2 x h
    have hb : E.project T b = x := sectionValueAt_project E e s hs 2 x h
    have hm : N • b ∈ (E.kernel T).range := by
      rw [← E.project_kernel, AddMonoidHom.mem_ker, map_nsmul,hb,hx]
    obtain ⟨v, hv⟩ := hm
    let iso := Scheme.ΓSpecIso (.of F)
    let w : Fin E.degree → Γ(T.left, ⊤) :=
      fun i => iso.inv.hom ((iso.hom.hom (v i) : F) / (N : F))
    have hw : N • w = v := by
      funext i
      change N • iso.inv.hom ((iso.hom.hom (v i) : F) / (N : F)) = v i
      rw [← map_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hN)]
      exact ConcreteCategory.congr_hom iso.hom_inv_id (v i)
    have hk : E.project T (E.kernel T w) = 0 := by
      rw [← AddMonoidHom.mem_ker, E.project_kernel]
      exact ⟨w, rfl⟩
    have hn : N • (b - E.kernel T w) = 0 := by
      rw [smul_sub, ← map_nsmul, hw, hv, sub_self]
    have hp : E.project T (b - E.kernel T w) = x := by rw [map_sub,hk,sub_zero,hb]
    rw [chartLift_eq E e s hN x _ hp hn,hn]
  · have ht : N • pureVectorLift E N x = 0 := by
      unfold pureVectorLift
      split
      · next h' => exact h'.choose_spec.2
      · exact smul_zero _
    rw [chartLift,dif_neg h]
    split <;> simp [ht]

#print axioms chartLift_torsion
end
end Q484.Height.MarkedProjectionData
