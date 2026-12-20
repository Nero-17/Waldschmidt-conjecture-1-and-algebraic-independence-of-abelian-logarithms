import Q484.JointCrystal.ManyPairGrid
import Q484.SingleCrystal.ChainNodeArchRatio
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Height.MarkedProjection Q484.Height.SigmaPeriods
open NumberField WeierstrassCurve.Affine Finset
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

theorem manyPairArchBound {S K : Type} [Fintype S] [Field K] [NumberField K]
    (g₂ g₃ : Option S → K) (C L : ℝ) (hc : 0 ≤ C) (hl : 0 ≤ L) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {G F : Type} [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    {N : ℕ} [NeZero N]
    (P : G → ManyNodePoints (fun i => markedShort (g₂ i) (g₃ i)) F N)
    (B : G → Option S × Fin 2 → F) (w : InfinitePlace F) (y : G),
    (∀ i j, ‖w.embedding (markedX (P y i j).val)‖ ≤ C*N^2) →
    (∀ i, ‖w.embedding (B y i)‖ ≤ L*N) →
    ∀ i, ‖w.embedding (ratio (point (manyPairValid P y) (manyPairValues P B y)) i)‖ ≤
      Real.exp (A*(1+Real.log N)) := by
  choose D hD bound using fun i => markedArchCurvePhysical (I:=Unit) (K:=fun _ => Empty)
    (g₂ i) (g₃ i) (fun _ j => j.elim) (fun _ j => j.elim)
  obtain ⟨A,hA,scale⟩ := curveSampleArchScale C L 1 (∑ i, D i) hc hl le_rfl
    (sum_nonneg fun i _ => hD i)
  refine ⟨A,hA,?_⟩
  intro G F _ _ _ _ N _ P B w y hx hb
  obtain ⟨r,hr,ha,hx',hb',_⟩ := scale N (NeZero.pos N)
  have hpos : 0 ≤ A*(1+Real.log N) :=
    le_trans (by have := sum_nonneg (s:=univ) (fun i _ => hD i); positivity) ha
  apply markedArchPoint w.embedding hpos
  intro ok
  have out (i : Option S) (j : Fin 2) :
      ‖w.embedding (gridAffineX (markedShort (g₂ i) (g₃ i)) (P y i j).val)‖ ≤ Real.exp (A*(1+Real.log N)) ∧
      ‖w.embedding (gridAffineY (markedShort (g₂ i) (g₃ i)) (P y i j).val)‖ ≤ Real.exp (A*(1+Real.log N)) := by
    have h := bound i F r hr w.embedding 0 N (fun _ => (P y i j).val)
      (fun _ k => k.elim) (fun _ => 0) (fun _ k => k.elim)
      (fun _ => ⟨ok i j,fun k => k.elim⟩) (fun _ k => k.elim)
      (fun _ k => k.elim) (fun _ k => k.elim) (fun _ => (hx i j).trans hx')
      (fun _ k => k.elim) (fun _ k => k.elim)
    have le := Real.exp_le_exp.mpr (le_trans (show 4*(D i+r) ≤ 4*((∑ t, D t)+r) from
      mul_le_mul_of_nonneg_left (add_le_add_left (single_le_sum (f:=D) (fun t _ => hD t) (mem_univ i)) _) (by norm_num)) ha)
    exact ⟨(h _ (.inl ⟨(),rfl⟩)).trans le,(h _ (.inr (.inl ⟨(),rfl⟩))).trans le⟩
  exact ⟨by change ‖w.embedding 0‖ ≤ _; rw [map_zero,norm_zero]; exact (Real.exp_pos _).le,fun i => (hb i).trans hb',
    fun i => (out i.1 i.2).1,fun i => (out i.1 i.2).2,fun _ k => k.elim,
    fun _ k => k.elim,fun _ k => k.elim⟩
#print axioms manyPairArchBound
end Q484.JointCrystal
