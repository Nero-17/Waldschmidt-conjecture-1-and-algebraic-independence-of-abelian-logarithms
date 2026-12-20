import Q484.JointCrystal.ManyPairGridAll
import Q484.JointCrystal.ManyPairChart
import Q484.JointCrystal.ManyPairModeGeometry
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.CrystalFull WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 1400000

theorem manyPairGridSafe {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (h : Fin d ≃ Letter ι) (A : Q484.CrystalFull.Frame ℂ) (U : ι → Q484.CrystalFull.Frame ℂ)
    (N : ℕ) [NeZero N] {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [DecidableEq Ω] [Algebra Ω ℂ]
    {E : Option ι → WeierstrassCurve.Affine K} (betti : ∀ i, CurveBetti (E i) Ω)
    (M : IntermediateField K Ω) [DecidableEq M] (P : (Fin d → ZMod N) → ManyNodePoints E M N)
    (hp : ∀ y i j, Point.map (W' := E i) (IsScalarTower.toAlgHom K M Ω) (P y i j).val =
      (manyNodeDecode betti N (y ∘ h.symm) i j).val)
    (periods : Option ι × Fin 2 → FW.Periods)
    {S : Option ι × Fin 2 → Finset ℂ} (origin : ∀ i, 0 ∈ S i) :
    ∀ x : HpGrid d N, (∀ i, ∀ u ∈ S i, ∀ t,
      (manyPairForms h A U).z i (hpComplexCenter x) - u ≠ FW.period (periods i) t) →
      manyPairValid P x.toAdd := by
  intro x hx
  apply manyPairChartKeep h N betti M P hp
  intro hm
  unfold manyPairChartSet at hm
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hm
  have hzero := (Finset.mem_filter.mp hi).2
  have hcoord (b : Fin 2) : hpComplexCenter x (h.symm (i.1,b,i.2)) = 0 := by
    have hb : x.toAdd (h.symm (i.1,b,i.2)) = 0 := congrFun hzero b
    change Complex.ofReal (((x.toAdd (h.symm (i.1,b,i.2))).val : ℝ) / (N:ℝ)) = 0
    simp [hb]
  apply hx i 0 (origin i) (0,0)
  simp [manyPairForms,manyPairRow,LinearMap.sum_apply,LinearMap.smul_apply,hcoord,FW.period]

#print axioms manyPairGridSafe
end Q484.JointCrystal

