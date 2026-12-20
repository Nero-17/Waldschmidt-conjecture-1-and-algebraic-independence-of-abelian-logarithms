import Q484.MixedSlots.ThreeGridTorsionEval
import Q484.MixedSlots.ThreeGridBetaRead
import Q484.MixedSlots.ThreeShiftBeta
import Q484.MixedSlots.ThreeGridVector
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.MixedSlots Q484.Crystal WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {N : ℕ} [NeZero N] {E : Fin 3 → WeierstrassCurve.Affine K}
  (d : ∀ i, CurveBetti (E i) L) (e : Fin 6 ≃ Fin 3 × Fin 2)
  {A : Type} (t : Multiplicative (Fin 6 → ZMod N) ≃ A)
  {M : Type} [Field M] [Algebra K M] [Algebra M L] [IsScalarTower K M L] [Normal K M]
  (U : (M ≃ₐ[K] M) →* (Matrix (Fin 6) (Fin 6) (ZMod N))ˣ)
  (hU : ∀ g : L ≃ₐ[K] L, (U (g.restrictNormal M)).val =
      (threeShiftColumn (fun i => (d i).finiteMatrix N (NeZero.ne N) g)).submatrix e e)
open Q484.FourierCut
open scoped PeriodPair
include hU in
theorem threeGridAllBeta [IsGalois M L]
    (i : Fin 3)
    (T : Point ((E i).baseChange L)) (ht : N • T = 0) (nt : T ≠ 0) :
    ∃ values : Fin 3 → M, ∀ [σ : Algebra L ℂ] (d' : ∀ i, CurveBetti (E i) L)
    (hi : ∀ i, LinearIndependent ℝ ![(d' i).Λ (1,0),(d' i).Λ (0,1)])
    (param : ∀ i, threeShiftParam d' hi i) (φ : M →+* ℂ) (g : L ≃ₐ[K] L),
      (∀ a, algebraMap L ℂ (g (algebraMap M L a)) = φ a) →
      ∀ x : Fin 6 → Fin N, threeShiftComplexPoint d' e x i = threeGridTorsionMap (E i) g T →
      ∀ j, φ (values j) = threeGridVector (threeShiftPair d' hi) (threeShiftArgument d' e)
        (threeShiftArgumentSecond e (threeShiftPeriods d' hi)) (fun k => (gridPoint x k : ℂ)) (i,j) := by
  obtain ⟨a,ha⟩ := threeGridTorsionXY d e U hU i
  let X := fun P => a P false + algebraMap K M (E i).b₂ / 12
  let Y := fun P => 2*a P true + algebraMap K M (E i).a₁*a P false + algebraMap K M (E i).a₃
  have sep (P) (hp : N • P = 0) (np : P ≠ 0) (ne : P ≠ T) (nn : P ≠ -T) : X P ≠ X T := by
    intro he
    have h := congrArg (algebraMap M L) (show a P false = a T false from add_right_cancel he)
    rw [ha P hp,ha T ht] at h
    exact trace_slope_coordinate _ T P nt np ne nn h.symm
  obtain ⟨b,hb⟩ := threeGridBetaRead (G := Point ((E i).baseChange L)) (N := N)
    ((d i).ha N (NeZero.ne N)) (Nat.pos_of_ne_zero (NeZero.ne N)) X Y T ht nt sep
  refine ⟨![b,X T,Y T],?_⟩
  intro σ d' hi param φ g hφ x hT j
  obtain ⟨z,η,v,secant,shift,add,mem,coord,hv,hz,hη⟩ :=
    threeShiftBeta d' e hi param x i (threeGridTorsionMap (E i) g) (threeGridTorsionInj (E i) g) T hT
  have hxy (P) (hp : N • P = 0) (np : P ≠ 0) :
      ℘[threeShiftPair d' hi i] (z P) = φ (X P) ∧ ℘'[threeShiftPair d' hi i] (z P) = φ (Y P) := by
    have he := threeGridTorsionEval (E i) P (a P) (ha P hp) g φ hφ
    exact ⟨(coord P np).1.trans he.1.symm,(coord P np).2.trans he.2.symm⟩
  have h := hb φ _ secant z η shift (fun P Q _ _ => add P Q) (fun P _ => mem P) hxy v hv
  have htxy := hxy T ht nt
  rw [hz,hη] at h
  rw [hz] at htxy
  fin_cases j
  · exact h
  · exact htxy.1.symm
  · exact htxy.2.symm
#print axioms threeGridAllBeta
end
end Q484.ChartPhysical

