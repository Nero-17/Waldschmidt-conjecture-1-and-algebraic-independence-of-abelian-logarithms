import Q484.QuantFull.MeasureStatement
namespace Q484.QuantTheta
open Q484.Geometry Q484.Mixed Q484.Quant
open scoped CategoryTheory.MonObj

theorem positiveOfLocal (main : allPlacesMixedLogarithm)
    (h : ∀
    {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic ℚ Ω]
    {L : Type} [NontriviallyNormedField L] [CharZero L]
    {p : ℕ} [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    [Algebra Ω L] (dense : Dense {z : L | IsAlgebraic ℚ_[p] z})
    {B : AbelianVariety Ω} {U : VectorExtension B} (hu : U.universal)
    {n : ℕ} {C : U.parameters (Fin n)} (hc : U.goodParameters C)
    {log : U.points →+ (Fin n → L)} (hl : U.normalizedLog p C log)
    {x : U.points} (hd : B.cyclicDense (U.project (fieldSource Ω) x))
    {T : Type} [Fintype T] {w : Ωˣ} (hw : (w : Ω) = p)
    {b : T → Ωˣ} (hb : independentModP w b)
    {f : Ωˣ →* Multiplicative L} (hf : NormalizedLog p (algebraMap Ω L) f)
    (hn : 0 < n) {r : ℕ} {D : ℝ} (hr : 2 ≤ r)
    (he : criticalExponent (n + Fintype.card T) r < D),
    IntegralMeasure (Sum.elim (log x) (fun i => (f (b i)).toAdd)) r D) :
    PositiveBoundedDegreeMixedLogarithm := by
  intro Ω _ _ _ _ p hp L _ _ _ _ _ _ dense B U hu
  obtain ⟨onto,logs⟩ := main Ω p L dense B U hu
  refine ⟨onto,?_⟩
  intro n C hc
  obtain ⟨log,hl,ind⟩ := logs n C hc
  refine ⟨log,hl,?_⟩
  intro x hd T _ w hw b hb f hf z
  refine ⟨ind x hd T w hw b hb f hf,?_⟩
  intro hn
  letI : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  exact measureStatement z (Nat.add_pos_left hn _) (fun _ hr _ he =>
    h dense hu hc hl hd hw hb hf hn hr he)

#print axioms positiveOfLocal
end Q484.QuantTheta
