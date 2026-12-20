import Q484.SingleCrystal.ChainVectorAwayRows
import Q484.JointCrystal.ManyNodeAwayDecoded
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false
open Q484.Crystal Real
open Q484.Height Q484.Height.MarkedUnit
set_option maxRecDepth 12000
theorem manyNodeVectorAwayPhysical {K I : Type} [Field K] [NumberField K] [Fintype I] [LinearOrder I]
    {A : (I ⊕ (Bool × Fin 2)) → AbelianVariety K} (V : ∀ i, VectorExtension (A i))
    (e : ∀ i, (A i).variety.left ⟶ space (Fin 3) K) [∀ i, IsClosedImmersion (e i)]
    (he : ∀ i, e i ≫ projection (Fin 3) K = (A i).variety.hom)
    (s : ∀ i j, standardObject (A i) (e i) j ⟶ (V i).total)
    (hs : ∀ i j, s i j ≫ (V i).projection = standardMap (A i) (e i) j)
    (k : ∀ i, Fin (V i).degree) (R : ∀ i, (V i).points)
    (c : (I ⊕ (Bool × Fin 2)) → K) (coeffs : (I ⊕ (Bool × Fin 2)) → Fin 5 → K) (hmodel : ∀ i, VectorAffineModel (e i) (coeffs i)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
    (M N : ℕ) [NeZero N], 0 < M → ∃ b : FinitePlace F → ℝ, (∀ v, 0 ≤ b v) ∧
      (∀ u, coefficientCost u b (fun _ => 0) ≤ B*(1+log (M*N : ℕ))) ∧
    ∀ {A₀ A₁ E : Type} [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup E]
    {J : I → Type} {d : ℕ} (idx : Fin d ≃ Col I (PairIndex I))
    (P₀ Q : E) (hQ : N • Q = P₀) (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (base : E →+ (I → A₁))
    (mark : ∀ i, J i → A₁) (aux : ∀ i, J i → Fin 3 → A₁)
    (X₀ : A₀ → F) (X : A₁ → F)
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → F)
    (recv : Finset (FinitePlace F)),
    (∀ y : Fin d → ZMod N,
      let r := y (idx.symm .scalar)
      let dec := curveModelDecode N P₀ Q hQ basis β₀ β (y ∘ idx.symm)
      let z := curveModelMarked N P₀ dec.1
      let a := fun j => (dec.2.1 j).val
      let t := fun j => (dec.2.2 j).val
      (∀ i, base z i ≠ 0) → (∀ j, t j ≠ 0) → (∀ j, a j ≠ 0) →
      ∀ i, manyNodeVectorRead (V i) (e i) (s i) (k i) (fun _ : Unit => R i) (c i) r ()
        (Sum.elim (fun j => X (base z j))
          (fun j : Bool × Fin 2 => if j.1 then X (t j.2) else X₀ (a j.2)) i)
        (vec r z a t i)) →
    let R := fun v : FinitePlace F => exp (2*log ((v ((M*N:ℕ):F))⁻¹))
    (∀ v ∉ recv, ∀ y : Fin d → ZMod N,
      let r := y (idx.symm .scalar)
      let dec := curveModelDecode N P₀ Q hQ basis β₀ β (y ∘ idx.symm)
      let z := curveModelMarked N P₀ dec.1
      let a := fun j => (dec.2.1 j).val
      let t := fun j => (dec.2.2 j).val
      N • z = r.val • P₀ → (∀ j, N • a j = 0) → (∀ j, N • t j = 0) →
      (∀ i, base z i ≠ 0 ∧ v (X (base z i)) ≤ R v) →
      (∀ i j, ∀ w ∈ slopeWindow (mark i j) (aux i j), base z i + w ≠ 0 ∧ v (X (base z i + w)) ≤ R v) →
      (∀ j, t j ≠ 0 ∧ v (X (t j)) ≤ R v) → (∀ j, a j ≠ 0 ∧ v (X₀ (a j)) ≤ R v) →


      ∀ i, v (vec r z a t i) ≤ exp (b v)) := by
  obtain ⟨B,hB,run⟩ := manyNodeVectorAwayRows V e he s hs k R c coeffs hmodel
  refine ⟨B,hB,?_⟩
  intro F _ _ _ M N _ hm
  obtain ⟨b,hb,cb,bound⟩ := run F M N hm
  refine ⟨b,hb,cb,?_⟩
  intro A₀ A₁ E _ _ _ J d idx P₀ Q hQ basis β₀ β base mark aux X₀ X vec recv read rad v hv y r dec z a t hz ha ht hx hw hT hA
  apply bound v r _ _ (read y (fun i => (hx i).1) (fun j => (hT j).1) (fun j => (hA j).1))
  rintro (i | ⟨_ | _,j⟩)
  · exact (hx i).2
  · exact (hA j).2
  · exact (hT j).2
#print axioms manyNodeVectorAwayPhysical
end Q484.JointCrystal
