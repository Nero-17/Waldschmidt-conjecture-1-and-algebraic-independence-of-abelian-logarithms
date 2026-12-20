import Q484.Crystal.ExceptionNeroFirstTowerMarked
open scoped PeriodPair

namespace Q484.Crystal.NeroFirstCopy
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Height Q484.HeightGrid Q484.HeightFull Q484.JointCrystal Q484.MixedSlots
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 8192

set_option maxRecDepth 10000
open WeierstrassCurve.Affine


theorem firstTowerFamily {I L F : Type} [Field L] [NumberField L] [Algebra L ℂ]
    [Field F] [CharZero F] [Algebra L F] [DecidableEq F] [Algebra F ℂ] [IsScalarTower L F ℂ]
    {A : (I ⊕ (I × Fin 4)) → AbelianVariety L} {E : ∀ r, VectorExtension (A r)}
    {e : ∀ r, (A r).variety.left ⟶ space (Fin 3) L} [∀ r, IsClosedImmersion (e r)]
    {s : ∀ r i, standardObject (A r) (e r) i ⟶ (E r).total}
    {c g₂ : (I ⊕ (I × Fin 4)) → L} (g₃ : (I ⊕ (I × Fin 4)) → L)
    (data : ∀ r, MarkedArchClassical (E r) (e r) (s r) (c r) (g₂ r))
    (reference : ∀ r, CurveBetti (markedShort (g₂ r) (g₃ r)) F)
    (proj : ∀ r, ℂ →+ (markedShort (algebraMap L ℂ (g₂ r)) (algebraMap L ℂ (g₃ r))).Point)
    (ker : ∀ r z, proj r z = 0 ↔ ∃ a, (data r).Λ a = z)
    (onto : ∀ r, Function.Surjective (proj r))
    {P : (I ⊕ (I × Fin 4)) → Prop} (arch : ∀ r, 0 < ((data r).periods.a / (data r).periods.b).im ∧
      (data r).X = FW.wp (data r).periods ∧
      (∀ z, (data r).S z ≠ 0 → HasDerivAt (data r).ζ (-(data r).X z) z) ∧ P r) :
    ∃ (bet : ∀ i : I, CurveBetti (markedShort (g₂ (.inl i)) (g₃ (.inl i))) F)
      (out : ∀ l : I × Fin 4, CurveBetti (markedShort (g₂ (.inr l)) (g₃ (.inr l))) F)
      (hi : ∀ i, LinearIndependent ℝ ![(bet i).Λ (1,0),(bet i).Λ (0,1)])
      (hi' : ∀ l, LinearIndependent ℝ ![(out l).Λ (1,0),(out l).Λ (0,1)]),
      (∀ i, 0 < ((bet i).Λ (1,0) / (bet i).Λ (0,1)).im) ∧
      (∀ l, 0 < ((out l).Λ (1,0) / (out l).Λ (0,1)).im) ∧
      (∀ i, (bet i).Λ = (data (.inl i)).Λ) ∧
      (∀ l, (out l).Λ = (data (.inr l)).Λ) ∧
      (∀ i v, (data (.inl i)).expV ((bet i).Λ v,(data (.inl i)).quasi v) = 0) ∧
      (∀ l z t, (data (.inr l)).expV (z,t) = 0 ↔
        ∃ v, (out l).Λ v = z ∧ (data (.inr l)).quasi v = t) ∧
      (∀ i, (bet i).exp = (markedTransport (markedComplexCurve (F:=F)
        (g₂ (.inl i)) (g₃ (.inl i)))).symm.toAddMonoidHom.comp (proj (.inl i))) ∧
      (∀ l, (out l).exp = (markedTransport (markedComplexCurve (F:=F)
        (g₂ (.inr l)) (g₃ (.inr l)))).symm.toAddMonoidHom.comp (proj (.inr l))) ∧
      (∀ i, (!![(bet i).Λ (1,0),(bet i).Λ (0,1);
        (data (.inl i)).quasi (1,0),(data (.inl i)).quasi (0,1)] :
        Matrix (Fin 2) (Fin 2) ℂ).det = 2 * Real.pi * Complex.I) ∧
      (∀ l, (!![(out l).Λ (1,0),(out l).Λ (0,1);
        (data (.inr l)).quasi (1,0),(data (.inr l)).quasi (0,1)] :
        Matrix (Fin 2) (Fin 2) ℂ).det = 2 * Real.pi * Complex.I) ∧
      (∀ (f : Fin 3 → I) j,
        let Ω := threeShiftPeriods (E := fun u => markedShort (g₂ (.inl (f u))) (g₃ (.inl (f u))))
          (fun u => bet (f u)) (fun u => hi (f u)) j
        (data (.inl (f j))).quasi (1,0) = Ω 1 0 ∧ (data (.inl (f j))).quasi (0,1) = Ω 1 1) ∧
      (∀ (f : Fin 3 → I × Fin 4) j,
        let Ω := threeShiftPeriods (E := fun u => markedShort (g₂ (.inr (f u))) (g₃ (.inr (f u))))
          (fun u => out (f u)) (fun u => hi' (f u)) j
        (data (.inr (f j))).quasi (1,0) = Ω 1 0 ∧ (data (.inr (f j))).quasi (0,1) = Ω 1 1) := by
  choose b h expon lat orient row using fun r => firstTowerMarked (data r) (g₃ r)
    (reference r) (proj r) (ker r) (onto r) (arch r)
  have det (r : (I ⊕ (I × Fin 4))) : (!![(b r).Λ (1,0),(b r).Λ (0,1);
      (data r).quasi (1,0),(data r).quasi (0,1)] :
      Matrix (Fin 2) (Fin 2) ℂ).det = 2 * Real.pi * Complex.I := by
    let d := fun _ : Fin 3 => b r
    let hi := fun _ : Fin 3 => h r
    let p := threeShiftPair (E := fun _ => markedShort (g₂ r) (g₃ r)) d hi 0
    have leg := entry75AnalyticHalf (b r).exp (b r).Λ (b r).hinj (b r).exactness p
      (threeShiftPeriods_range (E := fun _ => markedShort (g₂ r) (g₃ r)) d hi 0) (orient r)
    rw [(row r 0).1,(row r 0).2.1,Matrix.det_fin_two]
    change (b r).Λ (1,0) * (2 * tracePeriodZeta p ((b r).Λ (0,1) / 2)) -
      (b r).Λ (0,1) * (2 * tracePeriodZeta p ((b r).Λ (1,0) / 2)) = _
    linear_combination 4 * leg
  exact ⟨fun i => b (.inl i),fun l => b (.inr l),fun i => h (.inl i),fun l => h (.inr l),
    fun i => orient (.inl i),fun l => orient (.inr l),fun i => lat (.inl i),fun l => lat (.inr l),
    fun i => (row (.inl i) 0).2.2.1,fun l => (row (.inr l) 0).2.2.2,
    fun i => expon (.inl i),fun l => expon (.inr l),fun i => det (.inl i),fun l => det (.inr l),
    fun f j => ⟨(row (.inl (f j)) j).1,(row (.inl (f j)) j).2.1⟩,
    fun f j => ⟨(row (.inr (f j)) j).1,(row (.inr (f j)) j).2.1⟩⟩

#print axioms firstTowerFamily
end Q484.Crystal.NeroFirstCopy
