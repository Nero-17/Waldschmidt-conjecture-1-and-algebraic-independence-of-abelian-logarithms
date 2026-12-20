import Q484.HeightFull.RankAnalyticLift
namespace Q484.Height
open Filter Topology
open scoped Classical

theorem rankConeConverge {G F I : Type} [Field F] [TopologicalSpace F]
    [TopologicalSpace G] {l : Filter I}
    (X Y Z : G → F) (h : ‹TopologicalSpace G› = rankConeTopology X Y Z)
    (o : G) (hy : Y o ≠ 0) (u : I → G) (hn : ∀ᶠ i in l, Y (u i) ≠ 0)
    (tx : Tendsto (fun i => X (u i) / Y (u i)) l (𝓝 (X o / Y o)))
    (tz : Tendsto (fun i => Z (u i) / Y (u i)) l (𝓝 (Z o / Y o))) :
    Tendsto u l (𝓝 o) := by
  let r := fun a : G × Fˣ =>
    ((a.2 : F) * X a.1, (a.2 : F) * Y a.1, (a.2 : F) * Z a.1)
  letI : TopologicalSpace (G × Fˣ) := TopologicalSpace.induced r inferInstance
  have cf : Continuous (Prod.fst : G × Fˣ → G) := by
    rw [h]
    exact continuous_coinduced_rng
  let j := fun a : G => (a, if n : Y a ≠ 0 then Units.mk0 (Y a)⁻¹ (inv_ne_zero n) else 1)
  have hj (a : G) (n : Y a ≠ 0) : r (j a) = (X a/Y a,1,Z a/Y a) := by
    simp [r,j,n,div_eq_mul_inv,mul_comm]
  have tj : Tendsto (j ∘ u) l (𝓝 (j o)) := by
    rw [nhds_induced, tendsto_comap_iff]
    rw [hj o hy]
    exact (tx.prodMk_nhds ((tendsto_const_nhds (x := (1:F))).prodMk_nhds tz)).congr'
      (hn.mono fun i hi => (hj (u i) hi).symm)
  exact (cf.tendsto _).comp tj

end Q484.Height
#print axioms Q484.Height.rankConeConverge
