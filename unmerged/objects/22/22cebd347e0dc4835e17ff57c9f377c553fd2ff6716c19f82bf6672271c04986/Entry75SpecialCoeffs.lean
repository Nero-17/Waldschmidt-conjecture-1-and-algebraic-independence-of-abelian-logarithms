import Q484.JointCrystal.Entry75QuadLift
import Q484.JointCrystal.Entry75QuadCoeffs
import Q484.JointCrystal.Entry75Betti
import Q484.JointCrystal.Entry75QuadReduce
import Q484.JointCrystal.Entry75Dual
import Q484.CrystalFull.TransportExact
namespace Q484.JointCrystal
open Q484.Crystal Q484.CrystalFull
set_option maxHeartbeats 2800000
theorem entry75SpecialCoeffs {F H : Type*} [Field F] [CharZero F] [IsAlgClosed F] [DecidableEq F]
    [AddCommGroup H] [Nontrivial H] {A : Matrix (Fin 2) (Fin 2) F}
    (E : WeierstrassCurve F) [E.IsElliptic] (α : AddMonoid.End E.toAffine.Point)
    (lift : LiftShortAction E α A)
    (β : AddMonoid.End H) (red : E.toAffine.Point →+ H) (surj : Function.Surjective red)
    (comm : ∀ P, red (α P) = β (red P)) (ns : ∀ n : ℤ, ∃ x, β x ≠ n • x)
    (t : ℤ) (d : ℕ) (quad : ∀ P, β (β P) - t • β P + d • P = 0)
    (σ : F →+* ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℚ)
    (hb : B.det ≠ 0) (inter : B * (algebraMap ℚ ℂ).mapMatrix X = σ.mapMatrix A * B)
    : A.trace = (t:F) ∧ A.det = (d:F) ∧
      ∀ n : ℤ, (A - (n : Matrix (Fin 2) (Fin 2) F)).det ≠ 0 := by
  have rational : TraceRationalMap α := by
    obtain ⟨inst, atlas, u, G, hu, _, _⟩ := lift
    letI := inst
    obtain ⟨P, Q, _, ev⟩ := trace_formula_exists atlas α u hu
    exact ⟨P, Q, ev⟩
  have non : ∀ n : ℤ, ∃ x, α x ≠ n • x := by
    intro n
    obtain ⟨y, hy⟩ := ns n
    obtain ⟨x, rfl⟩ := surj y
    refine ⟨x, fun eq => hy ?_⟩
    rw [← comm, eq, map_zsmul]
  have relation := entry75QuadLiftFromReduction E α rational β red surj comm t d quad
  have sep := entry75Difference E lift (entry75PullGeometry E α non) (fun u fin => transport_exact u fin)
  have rel := entry75QuadLift E α non lift t d relation
  have nonscalar := entry75Betti σ A B X hb inter t d rel sep
  obtain ⟨ht, hd⟩ := entry75QuadCoeffs A t d nonscalar rel
  exact ⟨ht, hd, sep⟩

#print axioms entry75SpecialCoeffs
end Q484.JointCrystal
