import Q484.MixedFull.TrueVectorScale
import Q484.QuantFull.GridTupleMarked

open CategoryTheory AlgebraicGeometry NumberField Filter
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.Scales Q484.QuantTheta
open Q484.Projection Q484.Projection.ProjectiveChart Q484.AddChange
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem gridTupleScale {K I ρ : Type} [Field K] [NumberField K] [Fintype I] [Fintype ρ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom)
    (i : I) {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (hU : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i) = C.U)
    (hsil : SilvermanHeight (K := K) A) (dim : ℕ)
    {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ) :
    ∀ᶠ j in atTop, ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
        {n : ℕ} [NeZero (m j ^ k)] {T : Type} (e : Fin dim ≃ Fin n ⊕ T)
        (label : (Fin n ⊕ T → ZMod (m j ^ k)) →+ vectorPoints E T F)
        {B₀ : ℝ}, smoothR (m j)^2 ≤ B₀ →
        ∀ y, jointEnvelope (K := F) (fun z => ∃ a, mixedGridTuple e C label y a = z) B₀ := by
  filter_upwards [trueVectorHeightScale E f hf i C hU 0 hsil dim h k] with j hj
  intro F _ _ _ n _ T e label B₀ hB y
  have hz : (m j ^ k) • (0 : vectorPoints E T F).1 =
      restrictPoints E.total (fieldPointArrow K F) 0 := by
    rw [map_zero,Prod.fst_zero,smul_zero]
  exact (hj F e label 0 hz y).mono (fun _ h => h) hB

theorem gridTupleMarkedScale {K I ρ : Type} [Field K] [NumberField K] [Fintype I] [Fintype ρ]
    {A : AbelianVariety K} (E : VectorExtension A)
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hf : f ≫ projection I K = A.variety.hom)
    (i : I) {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (hU : E.projection.left ⁻¹ᵁ (f ⁻¹ᵁ U K i) = C.U)
    (hsil : SilvermanHeight (K := K) A) (dim : ℕ)
    {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ) :
    ∀ᶠ j in atTop, let N := m j ^ k
    ∀ (F : Type) [Field F] [NumberField F] [Algebra K F]
      {n : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]
      (e : Fin dim ≃ Fin n ⊕ T)
      (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
      (pureLabel : (Fin n → ZMod N) →+ E.ambientPoints F)
      (_ : ∀ v, (label v).1 = pureLabel (fun i => v (.inl i)))
      (ok : FinitePlace F → Bool → FullGrid (Fin n) N → Prop)
      (B : FinitePlace F → ℝ) (B₀ B₁ : ℝ),
      smoothR (m j)^2 ≤ B₀ → (∀ v, 0 ≤ B v) →
      (∀ s, coefficientCost s B (fun _ => 0) ≤ B₁) →
      (∀ v : FinitePlace F, (v (N : F))⁻¹ ≤ Real.exp (B v)) →
      (∀ (v : FinitePlace F) s z, ok v s z →
        ∀ (keep : chartKeep C 0 pureLabel z) j t,
        v (sectionValue C.U (C.coord t) (gridBlock 0 pureLabel z j).toMul.left
          (keep j)) ≤ Real.exp (B v)) →
      (∀ y, jointEnvelope (K := F) (fun z => ∃ a, mixedGridTuple e C label y a = z) B₀) ∧
      (∃ g : FinitePlace F → ℝ, (∀ v, 0 ≤ g v) ∧
        (∀ s, coefficientCost s g (fun _ => 0) ≤ B₁) ∧
        ∀ v y, y ∉ markedBad (ok v) → ∀ a, v (mixedGridTuple e C label y a) ≤ Real.exp (g v)) := by
  filter_upwards [gridTupleScale E f hf i C hU hsil dim h k] with j hj
  intro N F _ _ _ n _ T _ _ e label pureLabel hl ok B B₀ B₁ h₀ hb hc hn hs
  exact ⟨hj F e label h₀,gridTupleMarked e C label pureLabel hl ok B B₁ hb hc hn hs⟩

#print axioms gridTupleMarkedScale
end Q484.Mixed
