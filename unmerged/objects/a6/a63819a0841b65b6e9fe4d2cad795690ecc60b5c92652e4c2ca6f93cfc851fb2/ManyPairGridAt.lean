import Q484.JointCrystal.ManyPairGrid
namespace Q484.JointCrystal
open Q484.Height Q484.Height.SigmaPeriods Q484.Height.MarkedProjection WeierstrassCurve.Affine
variable {ι K M G : Type} [Field K] [Field M] [Algebra K M] [DecidableEq M] [Algebra M ℂ]
    {E : Option ι → WeierstrassCurve.Affine K} {N d : ℕ}
    (P : G → ManyNodePoints E M N) (B : G → Option ι × Fin 2 → M)

theorem manyPairGridAt (A : FrameForms (fun _ : Option ι × Fin 2 => Empty) d)
    (C : Option ι × Fin 2 → EllipticChart (fun _ : Option ι × Fin 2 => Empty))
    (u : ∀ i : Option ι × Fin 2, ℂ →+ (((E i.1).baseChange M).baseChange ℂ).Point)
    (aff : ∀ i t, (C i).S t ≠ 0 → ∃ he, u i t = Point.some ((C i).X t) ((C i).Y t / 2) he)
    (zeroes : ∀ i z, (C i).S z = 0 ↔ u i z = 0)
    (y : G) (hy : manyPairValid P y) (p : Fin d → ℂ)
    (hx : A.x p = 0)
    (hb : ∀ i, algebraMap M ℂ (B y i) = A.t i p - (C i).ζ (A.z i p))
    (hu : ∀ i, u i (A.z i p) = complexPointEmbedding (E i.1) M (P y i.1 i.2).val) :
    GridManyValues (algebraMap M ℂ) (manyPairValues P B y) A C p := by
  have h (i : Option ι × Fin 2) := gridAffineXY (E i.1) (u i) (aff i) (zeroes i)
    (P y i.1 i.2).val (A.z i p) (hu i) (hy i.1 i.2)
  exact ⟨(map_zero (algebraMap M ℂ)).trans hx.symm,hb,fun i => (h i).2.1,fun i => (h i).2.2,
    fun _ j => Empty.elim j,fun _ j => Empty.elim j,fun i => (h i).1,
    fun _ j => Empty.elim j,fun _ j => Empty.elim j⟩

#print axioms manyPairGridAt
end Q484.JointCrystal
