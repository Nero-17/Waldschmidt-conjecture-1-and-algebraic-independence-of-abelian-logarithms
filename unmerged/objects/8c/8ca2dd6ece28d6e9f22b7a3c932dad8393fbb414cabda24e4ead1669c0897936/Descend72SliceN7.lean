import Q484.CrystalFull.Descend72FiniteRootN7
import Q484.Crystal.SliceDegree
namespace Q484.CrystalFull
open Q484.Crystal IsLocalRing WeierstrassCurve
set_option maxHeartbeats 1800000
theorem descend72SliceN7 {A F K k : Type*} [CommRing A] [IsLocalRing A]
    [IsAdicComplete (maximalIdeal A) A] [NontriviallyNormedField F] [CompleteSpace F]
    [NormedField K] [NormedAlgebra F K] [IsUltrametricDist K] [CompleteSpace K]
    [IsAlgClosed K] [Field k] (j : A →+* F)
    (hr : ∀ a, residue A a = 0 → ‖algebraMap F K (j a)‖ < 1)
    (C : ValuationSubring K) (hC : ∀ x : K, x ∈ C ↔ ‖x‖ ≤ 1)
    (τ : ResidueField C ≃+* k) (t : C →+* k) [IsLocalHom t]
    (te : t = τ.toRingHom.comp (residue C))
    (i : A →+* C) (hi : ∀ a : A, (i a : K) = algebraMap F K (j a))
    (T : WeierstrassCurve A) (Y : WeierstrassCurve k) [Y.IsElliptic]
    (base : T.map (t.comp i) = Y)
    (W : WeierstrassCurve (PowerSeries A)) (l : Fin 5)
    (he : W.map (residue _) = (T.map PowerSeries.C).map (residue _))
    (ht : ∀ w : Fin 4 → ResidueField A,
      (∀ j : Fin 5, j ≠ l → sliceTangent (T.map (residue A)) w j = 0) → w = 0)
    (obstruction : ∀ v : Fin 5 → PowerSeries (ResidueField A),
      (∀ j, PowerSeries.constantCoeff (v j) = 0) →
      ∀ hu : IsUnit (1 + v 0), sliceChange v hu • W.map (PowerSeries.map (residue A)) =
        sliceShift ((T.map PowerSeries.C).map (PowerSeries.map (residue A))) l PowerSeries.X → False) :
    ∃ (M : IntermediateField F K) (B : Subring K) (_ : IsLocalRing B),
      FiniteDimensional F M ∧ (∀ x : K, x ∈ B ↔ x ∈ M ∧ ‖x‖ ≤ 1) ∧
      ∃ g : PowerSeries A →+* B, IsLocalHom g ∧ ‖(g PowerSeries.X : K)‖ < 1 ∧
        (∀ a : A, (g (PowerSeries.C a) : K) = algebraMap F K (j a)) ∧
        ∃ (e : VariableChange B) (ρ : B →+* C), IsLocalHom ρ ∧
          (∀ x : B, (ρ x : K) = (x : K)) ∧
          ∃ U N : WeierstrassCurve C,
          U = (sliceShift ((T.map PowerSeries.C).map g) l (g PowerSeries.X)).map ρ ∧
          N = (W.map g).map ρ ∧ U.map t = Y ∧ U.IsElliptic ∧ N.IsElliptic ∧ N.map t = Y ∧
          (e.map ρ).map t = 1 ∧ e.map ρ • N = U := by
  have hb (a : A) : ‖algebraMap F K (j a)‖ ≤ 1 := by
    rw [← hi]
    exact (hC _).mp (i a).property
  obtain ⟨M,B,hB,dim,ball,g,hg,hx,hc,e,shift,origin⟩ :=
    slice_integral_obstruction j hb hr W (T.map PowerSeries.C) l he (slice_tangent_residue T l ht) obstruction
  letI := hB
  letI := hg
  refine ⟨M,B,hB,dim,ball,g,hg,hx,hc,e,?_⟩
  exact descend72FiniteRootN7 M B ball C hC τ t te i T Y base W l g
    (fun a => (hc a).trans (hi a).symm) e shift origin

#print axioms descend72SliceN7
end Q484.CrystalFull
