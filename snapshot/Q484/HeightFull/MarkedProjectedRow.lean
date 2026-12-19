import Q484.HeightFull.MarkedDivisionRow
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
    (V : E.total.left.Opens) (hV : E.projection.left ⁻¹ᵁ (e ⁻¹ᵁ U L 2) ≤ V)
    (b₀ : Γ(E.total.left,V)) (R : I → E.points)



open Real WeierstrassCurve.Affine
variable {K : I → Type} [∀ i, Fintype (K i)]

include he hV in
theorem markedProjectedRow (A₀ : Fin 5 → L) (hmodel : VectorAffineModel e A₀)
    (g₂ g₃ : I → L) (u t : ∀ i, K i → L)
    {G : Type} [AddCommGroup G] (H : G → ℝ) (nonneg : ∀ x, 0 ≤ H x)
    (scale : ∀ (n : ℕ) x, H (n • x) = (n : ℝ)^2 * H x)
    (parallelogram : ∀ x y, H (x+y) + H (x-y) = 2*H x + 2*H y)
    (r : I → G) (marks : ∀ i, K i → G) (h₀ : ℝ) (hh₀ : 0 ≤ h₀) :
    let T := ((Fintype.card I : ℝ) + 2 * Fintype.card (Σ i, K i)) *
        (4 * (∑ i, H (r i)) + 4 * (∑ z : Σ i, K i, H (marks z.1 z.2)) + h₀)
    ∃ A' B : ℝ, 0 ≤ A' ∧ 0 ≤ B ∧
    ∀ (F : Type) [Field F] [NumberField F] [Algebra L F]
    (a : Values (F:=F) K) (ok : Prop) (xp xm : ∀ i, K i → F)
    (geo : ok → (∀ i j, a.U i j = algebraMap L F (u i j)) ∧ ∃
    (h : ∀ i, (markedShort (algebraMap L F (g₂ i)) (algebraMap L F (g₃ i))).Nonsingular
      (a.W i) (a.W' i/2))
    (k : ∀ i j, (markedShort (algebraMap L F (g₂ i)) (algebraMap L F (g₃ i))).Nonsingular
      (algebraMap L F (u i j)) (algebraMap L F (t i j)/2)), (∀ i j, a.W i ≠ algebraMap L F (u i j)) ∧
      (∀ i j, (2:ℕ) • Point.some _ _ (k i j) ≠ 0) ∧

      xp = (fun i j => markedX (Point.some _ _ (h i) + Point.some _ _ (k i j))) ∧
      xm = (fun i j => markedX (Point.some _ _ (h i) - Point.some _ _ (k i j))))
    (N j : ℕ) (hN : 0 < N) (hj : j ≤ N)
    (hx : ok → (j:F) / N = a.X)
    (Y : I → E.ambientPoints F) (projectPoint : E.ambientPoints F →+ G)
    (base : ∀ i, projectPoint (restrictPoints E.total (fieldPointArrow L F) (R i)) = r i)
    (Ω : Type) [Field Ω] (f : F →+* Ω) (X : G → Ω)
    (compareX : ∀ P x, f x = X P → affineHeight (fun _ : Unit => x) ≤ 2 * H P + h₀)
    (hw : ok → ∀ i, f (a.W i) = X (projectPoint (Y i)))
    (hp : ok → ∀ i k, f (xp i k) = X (projectPoint (Y i) + marks i k))
    (hm : ok → ∀ i k, f (xm i k) = X (projectPoint (Y i) - marks i k))
    (hY : ∀ i, N • Y i = j • restrictPoints E.total (fieldPointArrow L F) (R i))
    (chart : ok → ∀ i, (E.project _ (Y i)).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2)
    (hB₀ : ∀ h : ok, ∀ i, a.B i = ambientEval V (Y i).toMul (hV (chart h i)) b₀)
    (hX : ∀ h : ok, ∀ i, pivotRatios e 2 (E.project _ (Y i)) (chart h i) 0 = a.W i)
    (c : FinitePlace F → ℝ) (b : InfinitePlace F → ℝ)
    (C M : ℝ) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hc : ∀ v, 0 ≤ c v) (hb : ∀ v, 0 ≤ b v)
    (fixed : ∀ s, coefficientCost s c b ≤ C)
    (fin : ok → ∀ (v : FinitePlace F) i j, ∃ l : ℝ, l ≤ lambdaFinite (markedXs a xp xm) v ∧
      log (max 1 (max (v (a.Y i j)) (v ((a.Y i j)⁻¹)))) ≤ c v + M * l)
    (arch : ok → ∀ (v : InfinitePlace F) i j, ∃ l : ℝ, l ≤ lambdaInfinite (markedXs a xp xm) v ∧
      log (max 1 (max ‖v.embedding (a.Y i j)‖ ‖v.embedding ((a.Y i j)⁻¹)‖)) ≤ b v + M * l),
    let D := C + M * ((Fintype.card (I ⊕ (Σ i, K i) ⊕ (Σ i, K i)) : ℝ) / 2 * T)
    jointEnvelope (fun z => ∃ j, ratio (point ok a) j = z)
      (7 * ((1 + B + 4*(A'+T) + D) * (1+log N))) := by
  intro T
  obtain ⟨A',B,hA',hB,row⟩ := markedDivisionRow E e he V hV b₀ R A₀ hmodel g₂ g₃ u t
    H nonneg scale parallelogram r marks h₀ hh₀
  refine ⟨A',B,hA',hB,?_⟩
  intro F _ _ _ a ok xp xm geo N j hN hj hx Y projectPoint base Ω _ f X compareX hw hp hm hY chart hB₀ hX c b C M hC hM hc hb fixed fin arch
  have rel (i : I) : N • projectPoint (Y i) = j • r i := by
    rw [← map_nsmul, hY, map_nsmul, base]
  exact row F a ok xp xm geo N j hN hj hx (fun i => projectPoint (Y i)) rel
    (fun good i => compareX _ _ (hw good i)) (fun good i k => compareX _ _ (hp good i k))
    (fun good i k => compareX _ _ (hm good i k)) Y hY chart hB₀ hX c b C M hC hM hc hb fixed fin arch

#print axioms markedProjectedRow
end Q484.HeightFull
