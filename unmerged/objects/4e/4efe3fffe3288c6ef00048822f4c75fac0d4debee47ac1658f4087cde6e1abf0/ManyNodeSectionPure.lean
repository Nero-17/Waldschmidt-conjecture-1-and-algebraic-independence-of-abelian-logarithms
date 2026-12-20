import Q484.JointCrystal.ManyNodeSectionRow
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {L I : Type} [Field L] [NumberField L] [Fintype I] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) (k : Fin E.degree) (R : I → E.points)

open Real WeierstrassCurve.Affine
variable {K : I → Type} [∀ i, Fintype (K i)]

include he hs in
theorem manyNodeSectionPure (c : L) (A₀ : Fin 5 → L) (hmodel : VectorAffineModel e A₀)
    (g₂ g₃ : L)
    {Ω : Type} [Field Ω] (W : WeierstrassCurve.Affine Ω)
    (h : Ω → ℝ) (hh : ∀ x, 0 ≤ h x)
    (norm : ∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
      h (f x) = affineHeight (fun _ : Unit => x))
    (H : W.Point → ℝ)
    (parallelogram : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    (h₀ : ℝ)
    (diff : ∀ P, |h (markedX P) - 2 * H P| ≤ h₀) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
    (f : F →+* Ω) (model : (((markedShort g₂ g₃).baseChange F).map f).toAffine = W)
    (N j : ℕ) (hN : 0 < N) (hj : j ≤ N)
    (Q : I → A.pointsOver F)
    (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff) (vec : I → F)
    (ok : Prop) (good : ok → ∀ i, Q i ≠ 0)
    (hQ : ∀ i, N • Q i = 0)
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (hB : ok → ∀ i, ∀ Y : E.ambientPoints F, E.project _ Y = Q i → N • Y = 0 →
      ∀ hy : (E.project _ Y).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2,
      vec i = vectorAt E Y (sectionValueAt E e s 2 (E.project _ Y) hy) k / algebraMap L F c),
    let a := gridPhysical (J:=fun _ : I => Empty) (markedShort g₂ g₃) j N (fun i => aff (Q i))
      (fun _ l => Empty.elim l) vec (fun _ l => Empty.elim l)
    jointEnvelope (fun z => ∃ l, ratio (point ok a) l = z) (C * (1+log N)) := by
  obtain ⟨C,hC,row⟩ := manyNodeSectionRow (K:=fun _ : I => Empty) E e he s hs k (fun _ => 0)
    c A₀ hmodel g₂ g₃ (fun _ l => Empty.elim l) (fun _ l => Empty.elim l)
    W h hh norm H parallelogram (fun _ => 0) (fun _ l => Empty.elim l) h₀ diff 0 le_rfl
  refine ⟨C,hC,?_⟩
  intro F _ _ _ f model N j hN hj Q aff inj vec ok good hQ compat hB
  obtain ⟨Y,hy,hn⟩ := manyNodePureLift E e F hN Q hQ
  have heq : (fun (_ : I) (l : Empty) => (Empty.elim l : Point ((markedShort g₂ g₃).baseChange F))) =
      (fun _ l => aff (Empty.elim l)) := by funext _ l; exact Empty.elim l
  rw [heq]
  refine row F f model N j hN hj Q Y hy aff inj (fun _ l => Empty.elim l) vec
    (fun _ l => Empty.elim l) ok (fun ho i => ⟨good ho i,fun l => Empty.elim l⟩)
    (fun _ l => Empty.elim l) (fun _ l => Empty.elim l) (fun _ l => Empty.elim l)
    ?_ (fun _ l => Empty.elim l) ?_ compat (fun ho i => hB ho i _ (hy i) (hn i))
    (fun _ _ l => Empty.elim l)
  · intro i
    rw [map_zero,map_zero,map_zero,map_zero]
  · intro i
    rw [hn,map_zero,smul_zero]
#print axioms manyNodeSectionPure
end Q484.HeightFull
