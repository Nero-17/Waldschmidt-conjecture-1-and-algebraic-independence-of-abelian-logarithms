import Q484.JointCrystal.PureFrameOrbit
import Q484.JointCrystal.ManyNodeDecode
namespace Q484.JointCrystal
open Q484.Height Q484.Height.SigmaPeriods Q484.Height.MarkedProjection Q484.Quant
attribute [local instance] weierstrassAction
noncomputable section
variable {ι K M G : Type} [Field K] [Field M] [Algebra K M] [DecidableEq M]
    {E : Option ι → WeierstrassCurve.Affine K} {N d : ℕ}
    (P : G → ManyNodePoints E M N) (B : G → Option ι × Fin 2 → M)

def manyPairValid (y : G) : Prop := ∀ i j, (P y i j).val ≠ 0

def manyPairValues (y : G) : Values (F:=M) (fun _ : Option ι × Fin 2 => Empty) :=
  ⟨0,B y,fun i => gridAffineX (E i.1) (P y i.1 i.2).val,
    fun i => gridAffineY (E i.1) (P y i.1 i.2).val,
    fun _ j => Empty.elim j,fun _ j => Empty.elim j⟩

theorem manyPairGrid [NumberField K] [NumberField M] [IsScalarTower ℚ K M]
    (τ : M →ₐ[ℚ] ℂ) (A : FrameForms (fun _ : Option ι × Fin 2 => Empty) d)
    (C : Option ι × Fin 2 → EllipticChart (fun _ : Option ι × Fin 2 => Empty))
    (event : (M ≃ₐ[K] M) → Prop) (π : (M ≃ₐ[K] M) → Equiv.Perm G)
    (grid : G → Fin d → ℝ) {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hp : ∀ g y i j, P (π g y) i j = torsionTranslate N g (P y i j))
    (hb : ∀ g, event g → ∀ y, manyPairValid P y → ∀ i, g (B y i) = B (π g y) i)
    (hv : ∀ y, manyPairValid P y → 3 * η ≤ Metric.infDist (grid y) Ωᶜ →
      GridManyValues τ.toRingHom (manyPairValues P B y) A C (fun j => (grid y j : ℂ))) :
    ∀ g, event g → ∀ y, manyPairValid P y → 3 * η ≤ Metric.infDist (grid (π g y)) Ωᶜ →
      GridManyValues (orbitEmbedding τ g).toRingHom (manyPairValues P B y) A C
        (fun j => (grid (π g y) j : ℂ)) := by
  apply pureFrameOrbit τ A C event π grid (manyPairValid P) (manyPairValues P B) hv
  · intro g _ y hy i j
    rw [hp]
    change g • (P y i j).val ≠ 0
    exact fun h => hy i j (by simpa only [inv_smul_smul,smul_zero] using congrArg (fun z : ((E i).baseChange M).Point => g⁻¹ • z) h)
  intro g he y hy
  have hx (i) (p : ((E i).baseChange M).Point) :
      g (gridAffineX (E i) p) = gridAffineX (E i) (g • p) := by
    cases p with
    | zero => exact map_zero g
    | some x y h => rfl
  have hY (i) (p : ((E i).baseChange M).Point) :
      g (gridAffineY (E i) p) = gridAffineY (E i) (g • p) := by
    cases p with
    | zero => exact map_zero g
    | some x y h =>
      change g (2*y) = 2*g y
      rw [map_mul,map_ofNat]
  simp only [transport,manyPairValues,map_zero,hb g he y hy,hp,torsionTranslate,hx,hY]
  all_goals congr 1 <;> funext i j <;> exact Empty.elim j

#print axioms manyPairGrid
end
end Q484.JointCrystal

