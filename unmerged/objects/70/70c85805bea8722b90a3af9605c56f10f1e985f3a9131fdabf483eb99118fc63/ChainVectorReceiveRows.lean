import Q484.SingleCrystal.ChainVectorRead
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false
open Q484.Crystal
theorem manyNodeVectorReceiveRows {K T : Type} [Field K] [NumberField K] [Fintype T]
    {A : T → AbelianVariety K} (E : ∀ i, VectorExtension (A i))
    (e : ∀ i, (A i).variety.left ⟶ space (Fin 3) K) [∀ i, IsClosedImmersion (e i)]
    (he : ∀ i, e i ≫ projection (Fin 3) K = (A i).variety.hom)
    (s : ∀ i j, standardObject (A i) (e i) j ⟶ (E i).total)
    (hs : ∀ i j, s i j ≫ (E i).projection = standardMap (A i) (e i) j)
    (k : ∀ i, Fin (E i).degree) (R : ∀ i, (E i).points)
    (c : T → K) (hc : ∀ i, c i ≠ 0) (A₀ : T → Fin 5 → K) (hmodel : ∀ i, VectorAffineModel (e i) (A₀ i))
    (p : ℕ) [Fact p.Prime] :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {F : Type} [Field F] [NumberField F] [Algebra K F]
    {I J : Type} [Fintype I] [DecidableEq I] {D : T → Type}
    {d N : ℕ} [NeZero N] (idx : Fin d ≃ Col I J) (_ : ¬ p ∣ N)
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    {L : Type} [NormedField L] [Algebra Base L]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[Base] L))
    (_ : ∀ v z, ‖σ v z‖ = ‖algebraMap F (receiveField F p place v) z‖)
    (ok : (Fin d → ZMod N) → Prop) (a : (Fin d → ZMod N) → Values (F:=F) D)
    (π : T → CurveBoxBlock I)
    (bad : ↥(receivingPlaces F place) → CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N)),
    (∀ y, ok y → ∀ i, manyNodeVectorRead (E i) (e i) (s i) (k i) (fun _ : Unit => R i)
      (c i) (y (idx.symm .scalar)) () ((a y).W i) ((a y).B i)) →
    (∀ v y, ok y → ∀ i, curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar)) →
      ‖σ ((receivingIndex F place).symm v) ((a y).W i)‖ ≤ (p:ℝ)^12) →
    ∀ v y, ok y → ∀ i, curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar)) →
      ‖σ ((receivingIndex F place).symm v) ((a y).B i)‖ ≤ Real.exp H := by
  choose C hC run using fun i => manyNodeVectorReceive (E i) (e i) (he i) (s i) (hs i)
    (k i) (fun _ : Unit => R i) (A₀ i) (hmodel i) p (c i) (hc i)
  refine ⟨∑ i, C i, Finset.sum_nonneg (fun i _ => (hC i).le),?_⟩
  intro F _ _ _ I J _ _ D d N _ idx cop Base _ _ _ place _ _ L _ _ σ norm ok a π bad read hx v y hy i hi
  let w := (receivingIndex F place).symm v
  have h := run i F cop (y (idx.symm .scalar)) () _ _ (read y hy i) place w
    (σ w).toRingHom (norm w) (hx v y hy i hi)
  exact h.trans ((Finset.single_le_sum (f:=C) (fun j _ => (hC j).le)
    (Finset.mem_univ i)).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
#print axioms manyNodeVectorReceiveRows
end Q484.JointCrystal
